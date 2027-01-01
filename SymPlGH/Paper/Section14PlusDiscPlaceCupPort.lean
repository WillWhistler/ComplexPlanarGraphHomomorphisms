module

public import SymPlGH.Paper.Section14PlusDiscPlaceCupChild
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTreeAt
public import SymPlGH.Paper.Section14PlusDiscRotPortsPlus
public import SymPlGH.Paper.Section14DiscBitsComp

/-!
# The local tensor in the port of a cup placed in an identity (Section 14.10, Lemma 14.47)

A node whose local tensor in its port is the identity of a string is an identity of the port of a node of the program
(a scalar times such a node is that node), and the string is the string of that node (`Record.xAt_of_port_ident`). At
a cup placed in a front of such a node, the local tensor in the port of the cup placed is the identity of the string
with the cup of the string of the node inserted (`Record.partsAt'_placeCup_port_ident`); the counts of the letters of
the ports and the letters of the expansion asked for by `Record.nodeInvPort_placeCup` follow from the typing of the
node (`Record.placeCup_portTyping`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program

/-- **A node whose local tensor in its port is an identity** of a string: one step of the nodes, given the children. -/
theorem nodePartsWith_port_ident (ws : WordProgram)
    (leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Section14Composite.Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Section14Composite.Piece P)))
    (env : ℕ → Section14Composite.NodeParts P) (xs : ℕ → Option (CExpr P.R.signature))
    (ih : ∀ a u, (env a).port = some (.ident u) →
      ∃ q, q < ws.length ∧ xs a = some (.identity (Cat.flatAddr ws q, false)) ∧ u = Cat.flatW (ws.word q))
    (i : ℕ) (e : ENode) (hb : ∀ q, e = .ident q → q < ws.length) {w : Word}
    (ht : (nodePartsWith Cat ws leg K legs G rmd env i e).port = some (.ident w)) :
    ∃ q, q < ws.length ∧ Cat.nodePlus ws leg' K legs xs i e = some (.identity (Cat.flatAddr ws q, false)) ∧
      w = Cat.flatW (ws.word q) := by
  cases e <;> simp only [nodePartsWith, nodeParts] at ht
  case ident p =>
    simp only [Option.some.injEq, Term.ident.injEq] at ht
    exact ⟨p, hb p rfl, rfl, ht.symm⟩
  case mtensor a b =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨ta, -, tb, -, h⟩ := ht
    cases h
  case scalar c a => exact ih a w ht
  case apply =>
    unfold compParts at ht
    split at ht
    · split at ht <;> cases ht
    · cases ht
  case mcomp =>
    unfold regroupParts at ht
    split at ht
    · split at ht
      · cases ht
      · unfold compParts at ht
        split at ht
        · split at ht <;> cases ht
        · cases ht
    · unfold compParts at ht
      split at ht
      · split at ht <;> cases ht
      · cases ht
  case placeCup =>
    split at ht
    · obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp ht
      cases u <;> simp only [portCup, Option.some.injEq, reduceCtorEq] at hu
    · cases ht
  case fixed | fixedMap =>
    split at ht
    · simp only [localParts, Option.some.injEq] at ht
      cases ht
    · cases ht
  case cup => cases ht
  case detached =>
    split at ht
    · split at ht <;> cases ht
    · cases ht
  all_goals first | cases ht | split at ht <;> cases ht

variable (Cat K r leg cands) in
/-- **A node whose local tensor in its port is an identity of a string** has as expansion the identity of the port of
a node of the program, whose string is the string, at every leg map. -/
theorem Record.plusAt_of_port_ident (leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) :
    ∀ (j : ℕ) {w : Word}, (Record.partsAt' Cat leg cands K r j).port = some (.ident w) →
      ∃ q, q < r.program.length ∧ r.plusAt Cat leg' K j = some (.identity (Cat.flatAddr r.program q, false)) ∧
        w = Cat.flatW (r.program.word q) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro w ht
    by_cases hj : j < r.exprs.length
    · rw [partsAt'_eq_env Cat leg cands K r j hj] at ht
      rw [plusAt_eq Cat leg' K r j hj]
      have hb : ∀ q, r.exprs[j] = .ident q → q < r.program.length := by
        intro q hq
        have := hbelow _ (List.getElem_mem hj)
        rw [hq] at this
        exact this
      refine nodePartsWith_port_ident (Cat := Cat) (K := K) r.program leg' _ _ _ _ _ ?_ j _ hb ht
      intro a u hu
      obtain ⟨haj, hpa⟩ := envParts'_port Cat leg cands K r hu
      simp only [haj, ↓reduceIte]
      exact ih a haj hpa
    · rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hj)] at ht
      cases ht

local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐋𝐩" => Section14Composite.leafPorts Cat r.program
local notation "𝐭𝐏" => fun (c : List Item × List Item) (w : Word) =>
  (Term.tensor (.ident (w.take (discLetters Cat r.program c.1).length))
    (.tensor (.atom ((𝐊).cup (Cat.flatW (r.program.word p)))) (.ident (w.drop (discLetters Cat r.program c.1).length))) :
    Term Letter (Section14Composite.Piece P))

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

/-- **The local tensor in the port of a cup placed in an identity** is the identity of the string with the cup of the
string of the node inserted. -/
theorem Record.partsAt'_placeCup_port_ident {i p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n))
    {c : List Item × List Item} (hc : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c)
    {w : Word} (hw : (Record.envParts' Cat leg cands K r i a).port = some (.ident w)) :
    (Record.partsAt' Cat leg cands K r i).port = some (𝐭𝐏 c w) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, hc, hw, Option.bind_some, portCup]

/-- **The counts of the letters and the letters of the expansion at a cup placed in an identity**, as asked by
`Record.nodeInvPort_placeCup`: the node is the identity of the port of a node of the program; the ports of the
letters are single letters; the two parts of the split and the cup have the lengths of their strings; the expansion
of the cup placed has the letters of its local tensor in its port. -/
theorem Record.placeCup_portTyping (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    {i o p a n : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.placeCup p a n)) :
    ∀ c w, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.envParts' Cat leg cands K r i a).port = some (.ident w) →
      ∃ pA, Record.xAt Cat K r a = .identity pA ∧
        (∀ q ∈ 𝐋𝐩 (w.take (discLetters Cat r.program c.1).length), (portWordAt (𝐖) q).length = 1) ∧
        (∀ q ∈ 𝐋𝐩 (Cat.flatW (r.program.word p)), (portWordAt (𝐖) q).length = 1) ∧
        (∀ q ∈ 𝐋𝐩 (w.drop (discLetters Cat r.program c.1).length), (portWordAt (𝐖) q).length = 1) ∧
        (portLens (𝐖) (Cat.ports r.program c.1)).sum = (𝐋𝐩 (w.take (discLetters Cat r.program c.1).length)).length ∧
        (portLens (𝐖) (Cat.ports r.program c.2)).sum = (𝐋𝐩 (w.drop (discLetters Cat r.program c.1).length)).length ∧
        (𝐋𝐩 (Cat.flatW (r.program.word p))).length ≤ (Cat.flatW (r.program.word p)).length ∧
        (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length = (𝐋𝐩 (Cat.flatW (r.program.word p))).length ∧
        (discLetters Cat r.program c.1).length = (𝐋𝐩 (w.take (discLetters Cat r.program c.1).length)).length ∧
        w.length = (𝐋𝐩 (w.take (discLetters Cat r.program c.1).length)).length +
          (𝐋𝐩 (w.drop (discLetters Cat r.program c.1).length)).length ∧
        (portWordAt (𝐖) pA).length = w.length ∧
        inLettersC P.X (𝐖) (Record.xAt Cat K r i) = inLettersC P.X (𝐖) (flatten Cat r.program (𝐭𝐏 c w)) ∧
        𝐎 (Record.xAt Cat K r i) = 𝐎 (flatten Cat r.program (𝐭𝐏 c w)) := by
  intro c w hc hw'
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hp : p < r.program.length := by
    have := HD.below _ (List.mem_of_getElem? he)
    exact this
  obtain ⟨ha, hpa⟩ := envParts'_port Cat leg cands K r hw'
  obtain ⟨q, hq, hxa, hwq⟩ := Record.plusAt_of_port_ident Cat K r leg cands
    (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) HD.below a hpa
  have hxA : Record.xAt Cat K r a = .identity (Cat.flatAddr r.program q, false) := by simp [Record.xAt, hxa]
  have hpw : portWordAt (𝐖) (Cat.flatAddr r.program q, false) = w := by
    rw [portWordAt_flatAddr_false Cat r.program hq, hwq]
  obtain ⟨la, hla, hs⟩ := Option.bind_eq_some_iff.mp hc
  have hsplit := Record.xAt_out_split HD (ha.trans hi) hxa hla hs
  have hlenW : w.length = (discLetters Cat r.program c.1).length + (discLetters Cat r.program c.2).length := by
    have h1 := congrArg List.length hsplit
    rw [← length_runTgt_outL (X := P.X) (ws := 𝐖) _ 0, hxA] at h1
    simpa [runTgt, lettersAt, hpw] using h1
  have hL : Cat.Listed w := by rw [hwq]; exact listed_flatW Cat _
  obtain ⟨ci, hci, -⟩ := hw
  have hport := Record.partsAt'_placeCup_port_ident (Cat := Cat) (leg := leg) (cands := cands) he hc hw'
  obtain ⟨li, lo, -⟩ := Record.nodeLetters_port HD hnc hrot hS hi hci hport
  have h1 := length_leafPorts_pws Cat r.program (Cat.ports r.program c.1)
  have h2 := length_leafPorts_pws Cat r.program (Cat.ports r.program c.2)
  simp only [Section14Composite.leafPorts, List.length_map] at h1 h2
  refine ⟨_, hxA, portWordAt_leafPorts_length Cat r.program (fun x hx => hL x (List.mem_of_mem_take hx)),
    portWordAt_leafPorts_length Cat r.program (listed_flatW Cat _),
    portWordAt_leafPorts_length Cat r.program (fun x hx => hL x (List.mem_of_mem_drop hx)), ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hpw], li, by simp only [outPC]; rw [lo]⟩
  · simp only [Section14Composite.leafPorts, List.length_map, List.length_take]
    unfold discLetters at hlenW ⊢; omega
  · simp only [Section14Composite.leafPorts, List.length_map, List.length_drop]
    unfold discLetters at hlenW ⊢; omega
  · simp [Section14Composite.leafPorts]
  · rw [portWordAt_flatAddr_false Cat r.program hp]; simp [Section14Composite.leafPorts]
  · simp only [Section14Composite.leafPorts, List.length_map, List.length_take]; omega
  · simp only [Section14Composite.leafPorts, List.length_map, List.length_take, List.length_drop]; omega

end SymPlGH.Paper.Section14Record
