module

public import SymPlGH.Even.Direct.TerminalCutFresh
public import SymPlGH.Even.Direct.Compile.CompileProgram

/-!
# Every cut of a derived datum is a cut of its cap word

Lemma 14.37 (at a cut give the new pieces fresh addresses), Lemma 14.34 (the internal circles are cut).

The pieces of the cuts are written one per cut (`CompileProg.length_cutStarts`), so every cut letter of a derived datum
is a cut of the word of its cap in the decorated replay (`exists_mem_derivedCutsAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- **Every cut letter of a derived datum is a cut of its cap word** in the decorated replay. -/
theorem exists_mem_derivedCutsAt (dd : MacroState → RecipeDatum) (p : MacroState) {x : ℕ × ℕ}
    (hx : x ∈ (dd p).cuts) : ∃ c ∈ derivedCutsAt dd p x.1, c.1 = x.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hlen := CompileProg.length_cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts
  have hi' : i < ((dd p).cuts.zip
      (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2).length := by
    rw [List.length_zip, hlen, Nat.min_self]
    exact hi
  refine ⟨((dd p).cuts[i].2, ((dd p).cuts.zip (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1
    (dd p).cuts).2)[i].2), ?_, rfl⟩
  unfold derivedCutsAt
  refine List.mem_filterMap.mpr ⟨_, List.getElem_mem hi', ?_⟩
  simp [List.getElem_zip]

end SymPlGH.Record.Direct
