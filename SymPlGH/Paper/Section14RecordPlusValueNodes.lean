module

public import SymPlGH.Paper.Section14RecordPlusValueTrees
public import SymPlGH.Paper.Section14RecordPlusValueFold
public import SymPlGH.Paper.Section14RecordPlusValueRead
public import SymPlGH.Paper.Section14RecordStepInterface
public import SymPlGH.Paper.Section14RecordPlusRotSides

/-!
# The words of the ports, and the hypotheses of the value of `D⁺`

The ports of a list of items have the expansion of its word (`pws_ports`); a cut of a list of items after `n` letters
is a cut of the list whose first part has `n` letters (`splitItems_spec`); the expansion of a node of the expressions is
computed from the expansions of the nodes below it (`plusAt_eq`).

`ValueHyps`: the hypotheses of the value of `D⁺` on a record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped BigOperators

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {wk : ℕ → Word}

theorem splitItems_spec (ws : WordProgram) : ∀ (n : ℕ) (l : List Item) (c : List Item × List Item),
    splitItems ws n l = some c → l = c.1 ++ c.2 ∧ (itemsWord ws c.1).length = n
  | n, [], c, h => by
      unfold splitItems at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp_all [itemsWord]
      · simp at h
  | n, it :: l, c, h => by
      unfold splitItems at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp_all [itemsWord]
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨q, hq, rfl⟩ := h
          obtain ⟨h1, h2⟩ := splitItems_spec ws _ l q hq
          refine ⟨by simp [h1], ?_⟩
          show (itemsWord ws (it :: q.1)).length = n
          have e : itemsWord ws (it :: q.1) = it.word ws ++ itemsWord ws q.1 := by simp [itemsWord]
          rw [e, List.length_append, h2]; omega
        · simp at h

theorem splitItems_words (ws : WordProgram) {n : ℕ} {l : List Item} {c : List Item × List Item}
    (h : splitItems ws n l = some c) :
    itemsWord ws c.1 = (itemsWord ws l).take n ∧ itemsWord ws c.2 = (itemsWord ws l).drop n := by
  obtain ⟨h1, h2⟩ := splitItems_spec ws n l c h
  have e : itemsWord ws l = itemsWord ws c.1 ++ itemsWord ws c.2 := by rw [h1]; simp [itemsWord]
  rw [e, ← h2, List.take_left, List.drop_left]
  exact ⟨rfl, rfl⟩

section Ports

variable {ws : WordProgram}

theorem pws_ports (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a) :
    ∀ l : List Item, (∀ it ∈ l, it.InProgram ws) → Cat.pws ws (Cat.ports ws l) = Cat.flatW (itemsWord ws l)
  | [], _ => rfl
  | it :: l, hl => by
      have hr := pws_ports h hwl l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have e1 : Cat.ports ws (it :: l) = Cat.itemPorts ws it ++ Cat.ports ws l := by
        simp [PlusCatalogue.ports]
      have e2 : itemsWord ws (it :: l) = it.word ws ++ itemsWord ws l := by simp [itemsWord]
      rw [e1, e2, flatW_append, ← hr]
      simp only [PlusCatalogue.pws, List.flatMap_append]
      congr 1
      cases it with
      | node i b =>
          have hi : i < ws.length := hl _ List.mem_cons_self
          cases b <;> simp [PlusCatalogue.itemPorts, port_flat hi, Item.word, flatW_dual hwl]
      | wire a =>
          simp only [PlusCatalogue.itemPorts, Item.word, List.flatMap_map]
          have : ∀ x ∈ Cat.wl a, portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws x, false) = [x] := by
            intro x hx
            simp [portWordAt, Cat.word_leafAddr ws x (h.wl a x hx)]
          rw [List.flatMap_congr this]
          simp [PlusCatalogue.flatW]

theorem ports_map (h : PieceHyps Cat ws dimE) :
    ∀ l : List Item, (∀ it ∈ l, it.InProgram ws) →
      (Cat.ports ws l).map (portWordAt (Cat.plusProgram ws)) = Cat.portWords ws l
  | [], _ => rfl
  | it :: l, hl => by
      have hr := ports_map h l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp only [PlusCatalogue.ports, PlusCatalogue.portWords, List.flatMap_cons, List.map_append] at hr ⊢
      rw [hr]
      congr 1
      cases it with
      | node i b =>
          have hi : i < ws.length := hl _ List.mem_cons_self
          simp [PlusCatalogue.itemPorts, port_flat hi]
      | wire a =>
          simp only [PlusCatalogue.itemPorts, List.map_map]
          refine List.map_congr_left fun x hx => ?_
          simp [portWordAt, Cat.word_leafAddr ws x (h.wl a x hx)]

theorem ports_ok (h : PieceHyps Cat ws dimE) :
    ∀ l : List Item, (∀ it ∈ l, it.InProgram ws) → ∀ p ∈ Cat.ports ws l, Cat.PortOK ws p := by
  intro l hl p hp
  simp only [PlusCatalogue.ports, List.mem_flatMap] at hp
  obtain ⟨it, hit, hp⟩ := hp
  cases it with
  | node i b =>
      simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hp
      subst hp
      exact h.portOK_flat (hl _ hit) b
  | wire a =>
      simp only [PlusCatalogue.itemPorts, List.mem_map] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      have hidx : Cat.letters.idxOf x < Cat.letters.length := List.idxOf_lt_length_iff.mpr (h.wl a x hx)
      refine ⟨by simp [PlusCatalogue.leafAddr, PlusCatalogue.n1]; omega, fun y hy => ?_⟩
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_leafAddr ws x (h.wl a x hx),
        List.mem_singleton] at hy
      rw [hy]; exact h.old a x hx

end Ports

/-! ## The expansion node after node -/

theorem plusFrom_eq (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) :
    ∀ (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      Cat.plusFrom ws leg K legs acc.length acc es =
        foldApp (fun acc e => Cat.nodePlus ws leg K legs (fun j => acc.getD j none) acc.length e) acc es
  | _, [] => rfl
  | acc, e :: rest => by
      rw [PlusCatalogue.plusFrom]
      have := plusFrom_eq Cat ws leg K legs (acc ++ [Cat.nodePlus ws leg K legs (fun j => acc.getD j none) acc.length e])
        rest
      simp only [List.length_append, List.length_singleton] at this
      rw [this]
      rfl

/-- The expansion of the node at an address. -/
def Record.plusAt (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (r : Record) (i : ℕ) : Option (CExpr P.R.signature) :=
  (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD i none

theorem plusAt_eq (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (r : Record) (i : ℕ) (hi : i < r.exprs.length) :
    r.plusAt Cat leg K i = Cat.nodePlus r.program leg K (r.exprLegs K)
      (fun j => if j < i then r.plusAt Cat leg K j else none) i r.exprs[i] := by
  unfold Record.plusAt
  have := plusFrom_eq Cat r.program leg K (r.exprLegs K) [] r.exprs
  simp only [List.length_nil] at this
  rw [this, foldApp_getD _ _ _ hi, List.length_take, Nat.min_eq_left (by rw [length_foldApp]; omega)]
  congr 1
  funext j
  rw [getD_take]

/-! ## The hypotheses -/

/-- **The hypotheses of the value of `D⁺`** on a record: the laws of the kit, the hypotheses on the pieces, legs that
are readers or identities, a program that refers backwards, expressions that refer to nodes of the program,
well-typed nodes whose composites typecheck, and detached trees whose readouts spell their nodes. -/
structure ValueHyps (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit) (wk : ℕ → Word) (m : ℕ)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record) : Prop where
  laws : KitAtLaws Cat dimE K wk m
  pieces : PieceHyps Cat r.program dimE
  legs : LegsRead Cat r.program leg
  back : Backward r.program
  below : ∀ e ∈ r.exprs, e.NodesBelow r.program.length
  typed : r.WellTyped K
  exprTyped : r.ExprTyped K
  spells : ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV Cat r.program (Cat.side (K.wire w))
  rots : r.RotSides

end SymPlGH.Paper.Section14Record
