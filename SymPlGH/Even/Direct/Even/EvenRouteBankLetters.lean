module

public import SymPlGH.Even.Direct.Even.EvenRouteLetterCup
public import SymPlGH.Even.Direct.Even.EvenRouteDatum
public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable
public import SymPlGH.Even.Direct.Even.EvenRouteBankFrame

/-!
# The letters of the even datum placed on the palette

See Section 14.

* every code of the family on ports of the palette (`PortPlacement`); the frame on the concatenated
  words of the codes at the slots (`EvenDatumCore.frameWord`), at the ordered product of the code charts
  (`EvenDatumCore.frameChart`, isometric by `EvenDatumCore.frameChart_isometry`);
* a name in the forward orientation at a given placement on ports, the backward orientation at the
  genuine mate of that placement (`EvenDatumCore.letterPlacement`, `PortPlacement.mate`);
* a passage between two placed letters at their ports is a member at their words
  (`PortPlacement.mem_tensorWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

namespace PortPlacement

/-- Taking the mate twice gives the letter placement back. -/
theorem mate_mate {I : Type} [Fintype I] [DecidableEq I] (L : PortPlacement R I) : L.mate.mate = L := by
  obtain ⟨n, shore, current, chart, typed, iso, wire⟩ := L
  have hs : shore ∘ Fin.rev ∘ Fin.rev = shore := funext fun j => by simp
  have hc : (fun j : Fin n => -(-current j.rev.rev)) = current := funext fun j => by simp
  have hχ : reverseDualProbeChart (reverseDualProbeChart chart) = chart :=
    (⟨n, shore, current, chart, typed, iso, wire⟩ : PortPlacement R I).mate_mate_chart
  simp only [mate, PortPlacement.mk.injEq, true_and]
  exact ⟨heq_of_eq hs, heq_of_eq hc, heq_of_eq hχ⟩

variable {d : ℕ}

/-- Taking the mate commutes with casting. -/
theorem mate_cast {d' : ℕ} (h : d = d') (L : PortPlacement R (Fin d)) : (h ▸ L).mate = h ▸ L.mate := by
  subst h
  rfl

/-- **The cup of a letter placed with a mate placement of its dual** (Theorem 14.1). -/
theorem mem_cup_cast {d' : ℕ} [Nonempty (Fin d)] (L : PortPlacement R (Fin d)) (M : PortPlacement R (Fin d'))
    (h : d = d') (hM : M = h ▸ L.mate) :
    (Matrix.of fun (p : Fin d × (Fin d' × Unit)) (_ : Unit) =>
        if finCongr h.symm p.2.1 = p.1 then (1 : ℂ) else 0) ∈
      R.currentCodeMapBank (shores (.empty : Decision.Spaces.Word (Typed.Letter R))) (shores (L.pairWord M))
        (currents (.empty : Decision.Spaces.Word (Typed.Letter R))) (currents (L.pairWord M))
        (fun _ _ => 1 : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ) (L.pairChart M) := by
  subst h hM
  simpa using L.mem_cup

/-- **The cap of a letter placed with a mate placement of its dual** (Theorem 14.1). -/
theorem mem_cap_cast {d' : ℕ} [Nonempty (Fin d')] (X : PortPlacement R (Fin d')) (L : PortPlacement R (Fin d))
    (h : d' = d) (hL : L = h ▸ X.mate) :
    (Matrix.of fun (_ : Unit) (p : Fin d' × (Fin d × Unit)) =>
        if finCongr h p.1 = p.2.1 then (1 : ℂ) else 0) ∈
      R.currentCodeMapBank (shores (X.pairWord L)) (shores (.empty : Decision.Spaces.Word (Typed.Letter R)))
        (currents (X.pairWord L)) (currents (.empty : Decision.Spaces.Word (Typed.Letter R)))
        (X.pairChart L) (fun _ _ => 1 : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ) := by
  subst h hL
  simpa using X.mem_cap

/-- Two relabelled sequences, concatenated, are the concatenation relabelled. -/
theorem append_comp_cast₂ {T : Type*} {a b a' b' : ℕ} (ha : a' = a) (hb : b' = b) (u : Fin a → T)
    (v : Fin b → T) (h : a' + b' = a + b) :
    Fin.append (u ∘ Fin.cast ha) (v ∘ Fin.cast hb) = Fin.append u v ∘ Fin.cast h := by
  subst ha hb
  rfl

/-- **A passage between two placed letters at their ports is a member at their words.** -/
theorem mem_tensorWord {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (L : PortPlacement R I) (M : PortPlacement R J) {T : Matrix (J × I) (I × J) ℂ}
    (h : T ∈ R.currentCodeMapBank (Fin.append L.shore M.shore) (Fin.append M.shore L.shore)
      (Fin.append L.current M.current) (Fin.append M.current L.current)
      (orderedProductChart L.chart M.chart) (orderedProductChart M.chart L.chart)) :
    T ∈ R.currentCodeMapBank (Fin.append (shores L.word) (shores M.word)) (Fin.append (shores M.word) (shores L.word))
      (Fin.append (currents L.word) (currents M.word)) (Fin.append (currents M.word) (currents L.word))
      (orderedProductChart L.wordChart M.wordChart) (orderedProductChart M.wordChart L.wordChart) := by
  have hLM : len L.word + len M.word = L.n + M.n := by rw [L.len_word, M.len_word]
  have hML : len M.word + len L.word = M.n + L.n := by rw [L.len_word, M.len_word]
  have k := R.currentCodeMapBank_recastCuts (u' := Fin.append (shores L.word) (shores M.word))
    (v' := Fin.append (shores M.word) (shores L.word)) (p' := Fin.append (currents L.word) (currents M.word))
    (q' := Fin.append (currents M.word) (currents L.word)) h hLM hML
    (by rw [L.shores_word, M.shores_word, append_comp_cast₂ L.len_word M.len_word _ _ hLM])
    (by rw [L.shores_word, M.shores_word, append_comp_cast₂ M.len_word L.len_word _ _ hML])
    (by rw [L.currents_word, M.currents_word, append_comp_cast₂ L.len_word M.len_word _ _ hLM])
    (by rw [L.currents_word, M.currents_word, append_comp_cast₂ M.len_word L.len_word _ _ hML])
    (Equiv.refl _) (Equiv.refl _)
    (A' := orderedProductChart L.wordChart M.wordChart) (B' := orderedProductChart M.wordChart L.wordChart)
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (len L.word) (len M.word)).surjective z
      change orderedProductChart L.chart M.chart (Fin.append u v ∘ Fin.cast hLM.symm) (x, y) =
        orderedProductChart L.wordChart M.wordChart (Fin.append u v) (x, y)
      rw [← append_comp_cast₂ L.len_word.symm M.len_word.symm u v hLM.symm,
        orderedProductChart_apply_append, orderedProductChart_apply_append]
      rfl)
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (len M.word) (len L.word)).surjective z
      change orderedProductChart M.chart L.chart (Fin.append u v ∘ Fin.cast hML.symm) (x, y) =
        orderedProductChart M.wordChart L.wordChart (Fin.append u v) (x, y)
      rw [← append_comp_cast₂ M.len_word.symm L.len_word.symm u v hML.symm,
        orderedProductChart_apply_append, orderedProductChart_apply_append]
      rfl)
  simpa using k

end PortPlacement

/-- Placements of the names of a list, each on the ports of the dimension of its name. -/
abbrev NamePlacements (R : ResiduePalette P) (names : List ℕ) (dimOf : ℕ → ℕ) :=
  ∀ i : Fin names.length, PortPlacement R (Fin (dimOf names[i]))

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The placement of a datum letter** (Theorem 14.1): the forward orientation of a name at its
placement, the backward orientation at the genuine mate. -/
def letterPlacement (pl : NamePlacements R names dimOf)
    (j : Fin (2 * names.length)) : PortPlacement R (Fin (C.dim j)) :=
  cond (orientOf j) (pl (nameOf j)).mate (pl (nameOf j))

/-- When `i' = i` and `o'` is the flip of `o`, the placement of `i'` with orientation `o'` is the
    mate of the placement of `i` with orientation `o`, transported along the equality of
    dimensions. -/
theorem letterPlacement_general (pl : NamePlacements R names dimOf)
    (i i' : Fin names.length) (hi : i' = i) (o o' : Bool) (ho : o' = !o)
    (h : dimOf names[i] = dimOf names[i']) :
    cond o' (pl i').mate (pl i') = h ▸ (cond o (pl i).mate (pl i)).mate := by
  subst hi ho
  cases o
  · rfl
  · exact (PortPlacement.mate_mate _).symm

/-- **The dual letter is placed at the mate** (Theorem 14.1). -/
theorem letterPlacement_dual (pl : NamePlacements R names dimOf)
    (j : Fin (2 * names.length)) :
    C.letterPlacement pl (dualAt j) = (C.dim_dual j).symm ▸ (C.letterPlacement pl j).mate :=
  letterPlacement_general pl (nameOf j) (nameOf (dualAt j)) (nameOf_dualAt j) (orientOf j)
    (orientOf (dualAt j)) (by simp [dualAt]) _

/-- The placement of a letter is the transported mate of the placement of its dual. -/
theorem letterPlacement_of_dual (pl : NamePlacements R names dimOf)
    (j : Fin (2 * names.length)) :
    C.letterPlacement pl j = C.dim_dual j ▸ (C.letterPlacement pl (dualAt j)).mate := by
  rw [letterPlacement_dual, PortPlacement.mate_cast, PortPlacement.mate_mate]
  generalize C.dim_dual j = h
  generalize C.letterPlacement pl j = L
  revert h L
  generalize C.dim (dualAt j) = d'
  intro h L
  subst h
  rfl


/-- The word of the regular letter: the code words at the slots of the frame. -/
abbrev frameWord (codePl : ∀ s, PortPlacement R (C.family.X s)) : Decision.Spaces.Word (Typed.Letter R) :=
  frameCableWord (fun i => (codePl (C.sort i)).word)

/-- The frame chart: the ordered product of the code charts at the slots of the frame. -/
abbrev frameChart (codePl : ∀ s, PortPlacement R (C.family.X s)) :
    Matrix (Fin (len (C.frameWord codePl)) → Fin q ⊕ Fin q) (C.family.Tup C.sort) ℂ :=
  frameCableChart (fun i => (codePl (C.sort i)).word) (fun i => (codePl (C.sort i)).wordChart)

/-- The frame chart is an isometry. -/
theorem frameChart_isometry (codePl : ∀ s, PortPlacement R (C.family.X s)) :
    (C.frameChart codePl)ᴴ * C.frameChart codePl = 1 :=
  frameCableChart_isometry _ _ (fun i => (codePl (C.sort i)).wordChart_iso)

end EvenDatumCore

end SymPlGH.Record.Direct
