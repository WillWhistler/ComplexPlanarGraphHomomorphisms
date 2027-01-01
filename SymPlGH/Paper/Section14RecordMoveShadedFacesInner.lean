module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading
public import SymPlGH.Paper.Section14RecordMoveShadedFacesClean

/-!
# The content of the merged face, both opposite faces inner (Lemma 14.9(a), proof of Lemma 14.23)

The rotations of the contents of the two opposite faces in the merged content read the records' readings back from
the readings listed to end at the corners (`sb_rotation`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The rotation of an opposite content**: a face listed to end at a dart whose last entry starts with the stretch
`S` reads `legs S ++ X`; rotated by the letters of the darts after that dart and of `S`, `X ++ legs S` is the reading
of the face as the record lists it. -/
theorem sb_rotation (ws : WordProgram) (nm : Naming) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ)
    (hlen : f.2.1.length = f.1.length) (hi : i ∈ f.1) (S : List RItem) (X : List ℕ)
    (hS : S <+: (endAt ws f i).2.1.getLastD [])
    (hX : readingLegs ws nm (Record.faceReading ((endAt ws f i).1, (endAt ws f i).2.1, 0)) = readingLegs ws nm S ++ X) :
    (X ++ readingLegs ws nm S).drop ((readingLegs ws nm (Record.faceReading f)).length -
        ((endAt ws f i).2.2.2 + sbItemsLen ws S)) ++
      (X ++ readingLegs ws nm S).take ((readingLegs ws nm (Record.faceReading f)).length -
        ((endAt ws f i).2.2.2 + sbItemsLen ws S)) = readingLegs ws nm (Record.faceReading f) := by
  obtain ⟨e₁, e₂, e₃⟩ := endAt_legs ws nm f i 0 hlen hi
  set Dl := readingLegs ws nm ((f.2.1.drop (f.1.idxOf i + 1)).reverse.flatten)
  set Tl := readingLegs ws nm ((f.2.1.take (f.1.idxOf i + 1)).reverse.flatten)
  have hk : f.1.idxOf i < f.2.1.length := by have := List.idxOf_lt_length_of_mem hi; omega
  have hlast : (endAt ws f i).2.1.getLastD [] = f.2.1[f.1.idxOf i] := getLastD_rotate_idx f.2.1 _ hk []
  obtain ⟨rest, hrest⟩ := hS
  have hTl : Tl = readingLegs ws nm S ++ (readingLegs ws nm rest ++
      readingLegs ws nm ((f.2.1.take (f.1.idxOf i)).reverse.flatten)) := by
    simp only [Tl]
    rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.flatten_cons, ← hlast, ← hrest, readingLegs_append, readingLegs_append,
      List.append_assoc]
  have hX' : X = (readingLegs ws nm rest ++ readingLegs ws nm ((f.2.1.take (f.1.idxOf i)).reverse.flatten)) ++ Dl := by
    have := hX
    rw [e₂, hTl, List.append_assoc] at this
    exact (List.append_cancel_left this).symm
  rw [hX', e₁, ← e₃, ← readingLegs_length]
  exact rot_back Dl Tl (readingLegs ws nm S) _ hTl

end SymPlGH.Paper.Section14Record
