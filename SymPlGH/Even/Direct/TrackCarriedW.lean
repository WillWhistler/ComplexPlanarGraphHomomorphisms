module

public import SymPlGH.Even.Direct.Cut.CutGraphCarriedNode
public import SymPlGH.Even.Direct.NodeTurnsData

/-!
# The positions carried by the reader layers, without their members

See Lemmas 14.34 and 14.36. A reader layer on segments of one letter each, under one
member per segment, carries the decorated letters of the segments in order, the variables counted from its base
(`carriedAt_snd_unit`); the letter read at a place of a port is the letter of the segment there (`readRef_snd_unit`);
and the read layers of a node carry, for every strand start at one of its ports, the letter of the port at the place of
the start, under consecutive variables from the number of variables of the expression of the node
(`readsCarriedS`, `readsCarried_snd`). The positions do not depend on the members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Generic

variable (P : DecoProgram)

/-- **The decorated letters of segments of one letter each**: the letter node of every segment at its place `0`, in the
orientation of the segment. -/
def unitRefs (l : List (ℕ × Bool × Bool × ℕ)) : List (ℕ × ℕ × Bool) := l.map fun s => (s.1, 0, s.2.1)

/-- Zipping segments with members into unit references and projecting to the references gives the
    unit references of the segments. -/
theorem zipWith_snd_unit : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm), l.length ≤ ms.length →
    (List.zipWith (fun s m => (m, (s.1, 0, s.2.1))) l ms).map Prod.snd = unitRefs l
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | s :: l, m :: ms, h => by
      rw [List.zipWith_cons_cons, List.map_cons, zipWith_snd_unit l ms (by simpa using h)]
      rfl

/-- **On segments of one letter, under one member per segment, the decorated letters do not depend on the members.** -/
theorem letterRefs_snd_unit {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm} (hu : ∀ s ∈ l, P.len s.1 = 1)
    (hl : l.length ≤ ms.length) : (letterRefs P l ms).map Prod.snd = unitRefs l := by
  rw [letterRefs_unit P hu]
  exact zipWith_snd_unit l ms hl

/-- **A reader layer on segments of one letter carries their letters**, the variables counted from its base. -/
theorem carriedAt_snd_unit (base : ℕ) {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm}
    (hu : ∀ s ∈ l, P.len s.1 = 1) (hl : l.length ≤ ms.length) :
    (carriedAt P base l ms).map Prod.snd = (unitRefs l).mapIdx fun j x => (x, base + j) := by
  unfold carriedAt
  rw [← letterRefs_snd_unit P hu hl]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx]

/-- **The letter read at a place of a port of one-letter segments** is the letter of the segment there. -/
theorem readRef_snd_unit {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm} (hu : ∀ s ∈ l, P.len s.1 = 1)
    (hl : l.length ≤ ms.length) (n : ℕ) : (readRef P l ms n).2 = (unitRefs l).getD n (0, 0, false) := by
  unfold readRef
  rw [← letterRefs_snd_unit P hu hl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (letterRefs P l ms)[n]? <;> rfl

end Generic

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram)
  (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ws : WordProgram)

/-- **The positions carried by the read layers of a node**: for every strand start at a port of the row, the letter of
the port at the place of the start, under consecutive variables from `base`. -/
def readsCarriedS (endOf : ℕ → Bool) (row : List (ℕ × Bool)) :
    List (StrandStart × (ℕ × ℕ × ℕ)) → ℕ → List ((ℕ × ℕ × Bool) × ℕ)
  | [], _ => []
  | st :: rest, base =>
      if readPort endOf st ∈ row then
        ((unitRefs (segsQ (readPort endOf st))).getD (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length
            (0, 0, false), base) :: readsCarriedS endOf row rest (base + 1)
      else readsCarriedS endOf row rest base

/-- **The read layers of a node carry the letters of the ports at the places of its strand starts**, under one member
per segment of one letter, the ports of the row distinct. -/
theorem readsCarried_snd (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    {row : List (ℕ × Bool)} {mss : List (List AccTerm)} (hnd : row.Nodup)
    (hlen : List.Forall₂ (fun q ms => ms.length = (segsQ q).length) row mss)
    (hu : ∀ q ∈ row, ∀ s ∈ segsQ q, P.len s.1 = 1) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      (readsCarried P segsQ ws letter endOf e0 addr row mss pieces c).map Prod.snd =
        readsCarriedS segsQ ws endOf row pieces (nVars c)
  | [], _ => rfl
  | st :: rest, c => by
      have hl : mss.length = row.length := hlen.length_eq.symm
      by_cases hr : readPort endOf st ∈ row
      · simp only [readsCarried, hr, ↓reduceIte, readsCarriedS]
        rw [layerCarried_single P segsQ _ _ _ row mss hnd hr hl, List.singleton_append, List.map_cons,
          readsCarried_snd letter endOf e0 addr hnd hlen hu rest _]
        have hk : row.idxOf (readPort endOf st) < row.length := List.idxOf_lt_length_iff.mpr hr
        have hms : (segsQ (readPort endOf st)).length = (mss.getD (row.idxOf (readPort endOf st)) []).length := by
          have e := hlen.get (by omega) (by omega)
          simp only [List.get_eq_getElem] at e
          rw [List.getD_eq_getElem _ _ (by omega), e, List.getElem_idxOf hk]
        rw [readRef_snd_unit P (hu _ hr) hms.le]
        unfold readPieceOf
        rw [nVars_comp_readLayer, List.count_eq_one_of_mem hnd hr]
      · simp only [readsCarried, hr, ↓reduceIte, readsCarriedS]
        exact readsCarried_snd letter endOf e0 addr hnd hlen hu rest c

end Reads

end CutGraph

end SymPlGH.Record.Direct
