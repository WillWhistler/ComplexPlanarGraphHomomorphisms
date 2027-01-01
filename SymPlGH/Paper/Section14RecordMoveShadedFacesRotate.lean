module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesValue
public import SymPlGH.Paper.Section14RecordMoveWBClearRotate
public import SymPlGH.Paper.Section14RecordNormItems

/-!
# A face of a record listed to end at a dart (proof of Lemma 14.23)

Listed to end at one of its darts (`endAt`), a face of a record reads its old reading rotated: the items of the darts
after that dart move from the front to the end (`endAt_legs`), as many letters as the rotation `endAt` records. With
the items of the stretch at the front of the entry of that dart (the ends of the stretch on its edge), the rotation of
the content by these letters and those of the stretch reads the old reading from the rotated one (`rot_back`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem readingLegs_length (ws : WordProgram) (nm : Naming) : ∀ its : List RItem,
    (readingLegs ws nm its).length = sbItemsLen ws its
  | [] => rfl
  | it :: its => by
    simp only [readingLegs, List.flatMap_cons, List.length_append] at readingLegs_length ⊢
    rw [readingLegs_length ws nm its]
    simp [sbItemsLen, RItem.legs, length_names]

/-- **A face listed to end at one of its darts**: the old reading is `D T` and the new one `T D`, where `D` are the legs
of the items of the darts after it, as many as the letters by which `endAt` rotates. -/
theorem endAt_legs (ws : WordProgram) (nm : Naming) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) (c : ℕ)
    (hlen : f.2.1.length = f.1.length) (hi : i ∈ f.1) :
    readingLegs ws nm (Record.faceReading f) =
        readingLegs ws nm ((f.2.1.drop (f.1.idxOf i + 1)).reverse.flatten) ++
          readingLegs ws nm ((f.2.1.take (f.1.idxOf i + 1)).reverse.flatten) ∧
      readingLegs ws nm (Record.faceReading ((endAt ws f i).1, (endAt ws f i).2.1, c)) =
        readingLegs ws nm ((f.2.1.take (f.1.idxOf i + 1)).reverse.flatten) ++
          readingLegs ws nm ((f.2.1.drop (f.1.idxOf i + 1)).reverse.flatten) ∧
      (readingLegs ws nm ((f.2.1.drop (f.1.idxOf i + 1)).reverse.flatten)).length = (endAt ws f i).2.2.2 := by
  have hk : f.1.idxOf i + 1 ≤ f.2.1.length := by
    have := List.idxOf_lt_length_of_mem hi; omega
  obtain ⟨e₁, e₂⟩ := reverse_rotate_split f.2.1 (f.1.idxOf i + 1) hk
  refine ⟨?_, ?_, readingLegs_length _ _ _⟩
  · simp only [Record.faceReading]
    rw [e₂, List.flatten_append, readingLegs_append]
  · simp only [Record.faceReading, endAt]
    rw [e₁, List.flatten_append, readingLegs_append]

/-- **The rotation back**: with `T = J T'`, the list `T' D J` rotated as the content is reads `D T`. -/
theorem rot_back {α : Type} (Dl Tl Jl Tl' : List α) (h : Tl = Jl ++ Tl') :
    ((Tl' ++ Dl) ++ Jl).drop ((Dl ++ Tl).length - (Dl.length + Jl.length)) ++
        ((Tl' ++ Dl) ++ Jl).take ((Dl ++ Tl).length - (Dl.length + Jl.length)) = Dl ++ Tl := by
  subst h
  have e : (Dl ++ (Jl ++ Tl')).length - (Dl.length + Jl.length) = Tl'.length := by simp; omega
  rw [e, List.append_assoc, List.drop_left, List.take_left, List.append_assoc]

end SymPlGH.Paper.Section14Record
