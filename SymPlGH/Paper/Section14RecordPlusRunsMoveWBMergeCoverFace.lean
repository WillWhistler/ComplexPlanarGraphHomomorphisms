module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshRecord
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSides

/-!
# The faces of the merged record stand at the sides of their readings (Theorem 14.10, `The diagram`)

`Record.SlotOcc.transfer`: the occurrences in a list of ports standing at the sides of the letters `S` of a reading
of one record, or at old occurrences `T`, stand at the same sides in a second record with the same program, whose
items of the keys of `S` agree with the first (`Record.SideAgree`), provided the old occurrences are carried to
occurrences of the second record at the letters `T'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The cover of a list of ports carried to a second record** (see the head of the file). -/
theorem Record.SlotOcc.transfer {s s' : Record} {W : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T T' : List WPos}
    (hp : s'.program = s.program) (h : Record.SlotOcc Cat K s W S T) (hT : T'.length = T.length)
    (hside : ∀ (j κ c k : ℕ), S[j]? = some (κ, c, k) → Record.SideAgree s s' κ)
    (hblk : ∀ q < s.program.length, 0 < Record.itemLen Cat s q → ∀ L w R, W = L ++ w :: R →
      ∀ kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) w, ∀ f X,
      Record.WBlockAt Cat K s q (.content f X) → (∀ p < Record.itemLen Cat s q,
        T[Cat.pLen s.program L + occPos (Record.itemLen Cat s q) kd p]? =
          some (Record.wLetter Cat s q (.content f X) p)) →
      ∃ f' X', Record.WBlockAt Cat K s' q (.content f' X') ∧ ∀ p < Record.itemLen Cat s q,
        T'[Cat.pLen s.program L + occPos (Record.itemLen Cat s q) kd p]? =
          some (Record.wLetter Cat s' q (.content f' X') p)) :
    Record.SlotOcc Cat K s' W S T' := by
  have hL := itemLen_of_program Cat hp
  refine ⟨by rw [hp]; exact h.1, by rw [hT]; exact h.2.1, fun q hq hpos L w R hW kd hk => ?_⟩
  rw [hp] at hq hk ⊢
  rw [hL] at hpos ⊢
  rcases h.2.2 q hq hpos L w R hW kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX, hT₀⟩
  · have ha := hside _ κ c _ (hS 0 hpos)
    exact .inl ⟨κ, c, sd, (ha.sideOcc (Cat := Cat) q c sd).mpr hs, hS⟩
  · obtain ⟨f', X', hX', hT'⟩ := hblk q hq hpos L w R hW kd hk f X hX hT₀
    exact .inr ⟨f', X', hX', fun p hp' => hT' p hp'⟩

end SymPlGH.Paper.Section14Record
