module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoSiteMap
public import SymPlGH.Paper.Section14RecordPlusEntryValuesBendTurns

/-!
# The values of the copies of the strips of the evaluation expression (Section 14.10, Lemma 14.47;
Lemma 14.37)

The strip on `Y` of an island core stands for a crossing node of the detached tree in `D⁺`: the cup `Y Yᵛ` beside
the colour wire, the crossing of the colour wire with `Y` from its left (the inverse crossing: a second cup of `Y`, the
crossing table, a cap), and the subtree. The letter `j` of the target of the crossing carries the turn slot `j` of the
second cup. The strips of the island core of a node and the crossing nodes of its expansion in `D⁺` come in the same
order, and every crossing node has two cups, the second being the cup of its inverse crossing; so the strip `n` of a
node stands for the cup `2n + 1` of that node in `D⁺` (`Record.privStripSite`).

The strip reads that cup by reference: its letter `j` is the decorated letter of the turn slot `j` of the cup, with
its label read at private variables (`Record.privStripLab`), under one more decoration whose value is the member of
the occurrence of the node of the cup at the bend (`Record.privStripMember`). So its value at the letter `j` is the
value of the turn slot `j` of that cup in `D⁺` (`Record.privStripVal`, `privStripVal_eq_member`): the member times the
values of the decorations of the decorated letter of the slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Site

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool)

/-- **A strip table at the offset `h`** of the word nodes of an expression, as a test. -/
def stripAtB (trL : ℕ) (c : CExpr P.R.signature) (h : ℕ) : Bool :=
  match (wordNodesFrom c 0 0)[h]? with
  | some (_, _, .table l _ _) => l != trL && slL l
  | _ => false

/-- **A cup at the offset `h`** of the word nodes of an expression, as a test. -/
def cupAtB (c : CExpr P.R.signature) (h : ℕ) : Bool :=
  match (wordNodesFrom c 0 0)[h]? with
  | some (_, _, .cup _) => true
  | _ => false

/-- **The number of the strip at the offset `off` among the strips of its node**: the strips of the evaluation
expression before it with a tag of the same node. -/
def Record.privStripIdx (r : Record) (k off : ℕ) : ℕ :=
  ((Record.privWordTags Cat Ev K starts r).filter fun x =>
    decide (x.1 < off) && x.2.2.2.1 == k &&
      stripAtB slL Cat.transLabel (Record.evalWith Cat Ev K starts r).2 x.1).length

/-- **The cups of the node `k` of `D⁺`**, offset by offset. -/
def Record.pubNodeCups (r : Record) (k : ℕ) : List ℕ :=
  ((Record.pubWordTags Cat K r).filter fun x => x.2.2.2.1 == k && cupAtB (Record.plusD Cat K r) x.1).map Prod.fst

/-- **The site of a strip in `D⁺`**: the strip `n` of the node `k` of the evaluation expression, at the offset `off`,
stands for the cup `2n + 1` of the node `k` of `D⁺` (the cup of the inverse crossing of its crossing node). -/
def Record.privStripSite (r : Record) (off : ℕ) : Option (ℕ × ℕ × CExpr P.R.signature) :=
  (Record.privTagOf Cat Ev K starts r (off, 0, .cup (0, false))).bind fun τ =>
    ((Record.pubNodeCups Cat K r τ.1)[2 * Record.privStripIdx Cat Ev K starts slL r τ.1 off + 1]?).bind fun h =>
      (wordNodesFrom (Record.plusD Cat K r) 0 0)[h]?

/-- **The decorated letter of the turn slot `j` of a cup** of `D⁺` on the port `q`, for `j` below the length of the
word: the letter `j` of the decorated word of its node, counted from the end at a dual port. -/
def Record.pubCupLetter (r : Record) (q : ℕ × Bool) (j : ℕ) : DecoLetter :=
  ((Record.plusDecoProgram Cat wl K r).word q.1).getD
    (if q.2 then ((Record.plusDecoProgram Cat wl K r).word q.1).length - 1 - j else j) portDflt

/-- **The label of the letter `j` of a strip**: the label of the decorated letter of the turn slot `j` of its cup in
`D⁺`, its start variable read as a private variable (`varOf`). -/
def Record.privStripLab (varOf : ℕ → ℕ) (r : Record) (off j : ℕ) : ℕ × ℕ :=
  match Record.privStripSite Cat Ev K starts slL r off with
  | some (_, _, .cup q) => (varOf (Record.pubCupLetter Cat wl K r q j).2.1.1, (Record.pubCupLetter Cat wl K r q j).2.1.2)
  | _ => (0, 0)

end Site

section Values

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool)
  {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- **The value of the letter `j` of the copy of a strip**: the value of the turn slot `j` of its cup in `D⁺`, the
member of the occurrence of the node of the cup at the bend times the values of the decorations of the decorated letter
of the slot. -/
def Record.privStripVal (r : Record) (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (off j : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  match Record.privStripSite Cat Ev K starts slL r off with
  | some (_, o, .cup q) => Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩ *
      Record.decoProd Cat K r TL hτ code y startVal (Record.pubCupLetter Cat wl K r q j).2.2
  | _ => 1

/-- **The member factor of a strip**: the member of the occurrence of the node of its cup in `D⁺` at the bend, the value
of the decoration of the strip node over that cup. -/
def Record.privStripMember (r : Record) (y : List (Fin d)) (off : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  match Record.privStripSite Cat Ev K starts slL r off with
  | some (_, o, .cup q) => Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩
  | _ => 1

/-- **The value of a letter of a strip is its member factor times the values of the decorations of its decorated
letter in `D⁺`.** -/
theorem privStripVal_eq_member (r : Record) (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    {off hh o : ℕ} {q : ℕ × Bool} (hs : Record.privStripSite Cat Ev K starts slL r off = some (hh, o, .cup q))
    (j : ℕ) :
    Record.privStripVal Cat Ev wl K starts slL TL hτ code r y startVal off j =
      Record.privStripMember Cat Ev K starts slL TL hτ code r y off *
        Record.decoProd Cat K r TL hτ code y startVal (Record.pubCupLetter Cat wl K r q j).2.2 := by
  unfold Record.privStripVal Record.privStripMember
  rw [hs]

end Values

end SymPlGH.Paper.Section14Record
