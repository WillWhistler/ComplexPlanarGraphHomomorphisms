module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRerootItems
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverNorm

/-!
# Re-rooting keeps the cover of the faces (Lemma 14.39(d))

Re-rooting the trees (`Record.RerootItems B N r r'`) keeps the program, the expressions and the contents, and renames
the letters of the readings: the letter `k` of the side `c` of the key `κ` becomes the letter `k` of the side
`rerootCode B N κ c` of the key `rerootKey B N κ`. An occurrence of a node at a side of `r` is an occurrence at the
renamed side of `r'`, with the same letters of its port, since the side reads the same string
(`Record.RerootItems.sideDual`). So re-rooting keeps the cover of the faces (`faceCover_reroot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The renaming of the letters of the readings by re-rooting. -/
def rerootSlot (B : ℕ) (N : List ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (rerootKey B N s.1, rerootCode B N s.1 s.2.1, s.2.2)

section Reroot

variable {B : ℕ} {N : List ℕ} {r r' : Record} (h : Record.RerootItems B N r r')
include h

/-- **An occurrence at a side of `r` is an occurrence at the renamed side of `r'`.** -/
theorem Record.RerootItems.sideOcc {q κ c : ℕ} {sd : ℕ × Bool} (hs : Record.SideOcc Cat r q κ c sd) :
    Record.SideOcc Cat r' q (rerootKey B N κ) (rerootCode B N κ c) sd := by
  obtain ⟨h1, p', h2, h3⟩ := hs
  have hκ : κ < B := by
    rcases h1 with ⟨p'', hp, -⟩ | ⟨p'', d, hp, -⟩
    · exact h.side_key (.inl ⟨p'', hp⟩)
    · exact h.side_key (.inr ⟨p'', d, hp⟩)
  refine ⟨?_, p', ?_, ?_⟩
  · rcases h1 with ⟨p'', hp, hc⟩ | ⟨p'', d, hp, hc⟩
    · exact .inl ⟨p'', h.cross_of hp, rerootCode_lt_two.mpr hc⟩
    · exact .inr ⟨p'', d, h.read_of hp, rerootCode_eq_two.mpr hc⟩
  · rcases h2 with hp | ⟨d, hp⟩
    · exact .inl (h.cross_of hp)
    · exact .inr ⟨d, h.read_of hp⟩
  · rw [h.program, h.sideDual hκ c]; exact h3

/-- **Re-rooting keeps the cover of the faces.** -/
theorem faceCover_reroot (hc : FaceCover Cat K r) : FaceCover Cat K r' := by
  refine faceCover_of_same h.same (rerootSlot B N) ?_ (fun f => by rw [h.readingSlots]; rfl) hc
  intro q _ _ κ c sd hs
  exact ⟨rerootKey B N κ, rerootCode B N κ c, sd, h.sideOcc hs, fun p _ => rfl⟩

end Reroot

end SymPlGH.Paper.Section14Record
