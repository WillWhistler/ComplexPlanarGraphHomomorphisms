module

public import SymPlGH.Even.Direct.Route.RoutePhysicalWord
public import SymPlGH.Even.Direct.Even.EvenRouteFullFiniteType
public import SymPlGH.Even.Direct.Route.RouteLetterPlacement
public import SymPlGH.Even.Direct.Route.RouteRailPlacement

/-!
# The letters of the even datum placed on their physical words

Theorem 14.1 (a letter is a supported carrier on its physical word; the
genuine dual is read on the reversed word with the negated currents and the conjugate coordinates), Theorem 14.1 (the
physical strands on one port).

A placement of a letter is **placed as** a physical word `f` with currents `cur` and coordinates `emb`
(`PortPlacement.PlacedAs`) when it has the ports of `f`, the currents `cur` and the chart `emb` on the colourings.
Its genuine mate is then placed as the reversed word, with the reversed negated currents and the conjugate reversed
coordinates (`PlacedAs.mate`). An entrance letter at its local placement (`EntranceLetter.placedAs_localPlacement`)
and a physical strand at its rail placement (`placedAs_railPlacement`) are placed as their physical words. If every
name of the datum is placed as the physical word of its letter, every letter of a name, in both orientations, is a
physical letter of the full placed alphabet (`EvenDatumCore.physicalLetter_full`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The list of a reversed function is the reversed list. -/
theorem placed_ofFn_rev {α : Type} {m : ℕ} (z : Fin m → α) :
    List.ofFn (fun k => z (Fin.rev k)) = (List.ofFn z).reverse := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  simp only [List.length_ofFn] at h₁
  omega

/-- The entry at a reversed index is the entry of the reversed list. -/
theorem getD_rev {α : Type} (l : List α) (d : α) {m : ℕ} (hm : m = l.length) (j : Fin m) :
    l.getD j.rev.val d = l.reverse.getD j.val d := by
  have hj : j.val < l.length := hm ▸ j.isLt
  have hr : j.rev.val < l.length := hm ▸ j.rev.isLt
  rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_reverse]
  congr 1
  simp only [Fin.val_rev]
  omega

namespace PortPlacement

variable {d : ℕ}

/-- **A placement is placed as a physical word** (Theorem 14.1): it has the ports of the word `f`, the currents
`cur`, and the chart `emb` on the colourings. -/
structure PlacedAs (Pl : PortPlacement R (Fin d)) (f : List Bool) (cur : List R.PortCurrent)
    (emb : ℕ → List (Fin q ⊕ Fin q) → ℂ) : Prop where
  length : Pl.n = f.length
  currLength : cur.length = f.length
  shore : ∀ j, Pl.shore j = f.getD j.val false
  curr : ∀ j, Pl.current j = cur.getD j.val 0
  chart : ∀ z i, Pl.chart z i = emb i.val (List.ofFn z)

variable {Pl : PortPlacement R (Fin d)} {f : List Bool} {cur : List R.PortCurrent}
  {emb : ℕ → List (Fin q ⊕ Fin q) → ℂ}

/-- A placed letter has the length of its fine word. -/
theorem PlacedAs.len_word (h : PlacedAs Pl f cur emb) : len Pl.word = f.length :=
  Pl.len_word.trans h.length

/-- The shores of a placed letter are its fine word. -/
theorem PlacedAs.shores_word (h : PlacedAs Pl f cur emb) (j : Fin (len Pl.word)) :
    shores Pl.word j = f.getD j.val false := by
  rw [Pl.shores_word, Function.comp_apply, h.shore, Fin.val_cast]

/-- The currents of the word of a placed letter are the currents it is placed with. -/
theorem PlacedAs.currents_word (h : PlacedAs Pl f cur emb) (j : Fin (len Pl.word)) :
    currents Pl.word j = cur.getD j.val 0 := by
  rw [Pl.currents_word, Function.comp_apply, h.curr, Fin.val_cast]

/-- The word chart of a placed letter is its embedding. -/
theorem PlacedAs.wordChart (h : PlacedAs Pl f cur emb) (z : Fin (len Pl.word) → Fin q ⊕ Fin q) (i : Fin d) :
    Pl.wordChart z i = emb i.val (List.ofFn z) := by
  change Pl.chart (z ∘ Fin.cast Pl.len_word.symm) i = _
  rw [h.chart]
  exact congrArg _ (List.ofFn_congr Pl.len_word z).symm

/-- **The genuine mate of a placed letter is placed as the reversed word** (Theorem 14.1), with the reversed negated
currents and the conjugate reversed coordinates. -/
theorem PlacedAs.mate (h : PlacedAs Pl f cur emb) :
    PlacedAs Pl.mate f.reverse ((cur.map Neg.neg).reverse) (fun i c => star (emb i c.reverse)) where
  length := by rw [List.length_reverse]; exact h.length
  currLength := by rw [List.length_reverse, List.length_map, List.length_reverse]; exact h.currLength
  shore j := (h.shore (Fin.rev (n := Pl.n) j)).trans (getD_rev f false h.length j)
  curr j := by
    have e : Pl.mate.current j = -Pl.current (Fin.rev (n := Pl.n) j) := rfl
    have hr : (Fin.rev (n := Pl.n) j).val < cur.length := h.currLength ▸ h.length ▸ (Fin.rev (n := Pl.n) j).isLt
    rw [e, h.curr, ← getD_rev _ 0 (h.length.trans (by rw [List.length_map, h.currLength])) j,
      List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map]
  chart z i := by
    have e : Pl.mate.chart z i = star (Pl.chart (fun k => z (Fin.rev (n := Pl.n) k)) i) := rfl
    rw [e, h.chart]
    congr 2
    exact placed_ofFn_rev (m := Pl.n) z

end PortPlacement

open Classical in
/-- The coordinates of a physical strand on its one port: the colour `j` of the shore `s`. -/
def railEmbed (s : Bool) (j : ℕ) (w : List (Fin q ⊕ Fin q)) : ℂ :=
  if ∃ h : j < q, w = [strandColour s ⟨j, h⟩] then 1 else 0

/-- The indicator of a strand colour is the rail embedding. -/
theorem railEmbed_apply (s : Bool) (z : Fin 1 → Fin q ⊕ Fin q) (j : Fin q) :
    (if z 0 = strandColour s j then (1 : ℂ) else 0) = railEmbed s j.val (List.ofFn z) := by
    have hz : List.ofFn z = [z 0] := by simp
    rw [hz, railEmbed]
    have e : (∃ h : j.val < q, [z 0] = [strandColour s ⟨j.val, h⟩]) ↔ z 0 = strandColour s j :=
      ⟨fun ⟨_, h⟩ => List.singleton_inj.mp h, fun h => ⟨j.isLt, by rw [h]⟩⟩
    simp only [e]

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **A letter of a name placed as its physical word is a physical letter of the full placed alphabet**
(Theorem 14.1): the forward orientation at the placement of its name, the dual orientation at the genuine mate. -/
theorem physicalLetter_full (codePl : ∀ s, PortPlacement R (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement R (Fin (dimOf names[i]))) (fine : ℕ → List Bool)
    (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ) (cur : ℕ → List R.PortCurrent) (a : Letter)
    (h : (pl (C.nameIdx a.1)).PlacedAs (fine a.1) (cur a.1) (embed a.1)) :
    PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a := by
  obtain ⟨x, o⟩ := a
  have hn : nameOf (C.lo (x, o)) = C.nameIdx x := nameOf_nameLetter _ _
  have h0 : (pl (nameOf (C.lo (x, o)))).PlacedAs (fine x) (cur x) (embed x) := by rw [hn]; exact h
  have ho : orientOf (C.lo (x, o)) = o := orientOf_nameLetter _ _
  have hP : C.letterPlacement pl (C.lo (x, o)) =
      cond o (pl (nameOf (C.lo (x, o)))).mate (pl (nameOf (C.lo (x, o)))) := by
    change cond (orientOf (C.lo (x, o))) _ _ = _
    rw [ho]
    rfl
  cases o
  · have h' : (C.letterPlacement pl (C.lo (x, false))).PlacedAs (fine x) (cur x) (embed x) := by
      rw [hP]; exact h0
    exact ⟨h'.len_word, h'.shores_word, h'.currLength, h'.currents_word, h'.wordChart⟩
  · have h' : (C.letterPlacement pl (C.lo (x, true))).PlacedAs (fine x).reverse ((cur x).map Neg.neg).reverse
        (fun i c => star (embed x i c.reverse)) := by
      rw [hP]; exact h0.mate
    exact ⟨h'.len_word, h'.shores_word, h'.currLength, h'.currents_word, h'.wordChart⟩

end EvenDatumCore

end SymPlGH.Record.Direct
