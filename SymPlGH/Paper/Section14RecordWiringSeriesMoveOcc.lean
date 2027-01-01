module

public import SymPlGH.Paper.Section14RecordWiringSeriesWBMove
public import SymPlGH.Paper.Section14RecordWiringSeriesOcc
public import SymPlGH.Paper.Section14RecordWiringSeries

/-!
# A move keeping the occurrences of the old nodes is a row of steps of the wiring record (Lemma 14.39 (b), (d))

A move that keeps the description of the run (`MoveSpec`), the invariant of the expansion and its companions
(`MoveSpecPlusCoverN`) and the occurrences of the old nodes (`MoveSpecOcc`) is one step of the wiring record: its
program is written after the one before, and it acts on the runs in series below the length of the program before it
(`Record.RunSeriesBelow.of_occ`). So it is a row of steps (`moveSpecSeries_of_occ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}
  {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **A move keeping the occurrences of the old nodes is a row of steps of the wiring record** (Lemma 14.39 (b),
(d)), for a flat catalogue: one step, by the occurrences. -/
theorem moveSpecSeries_of_occ {kind : MoveKind} {op : Record → ℕ → Option Record} (hFC : Cat.FlatCat)
    (hMS : MoveSpec D K Kt letters decs PM kind op) (hMP : MoveSpecPlusCoverN Cat K D Kt letters decs PM kind op)
    (hMO : MoveSpecOcc Cat K D Kt letters decs PM kind op) :
    MoveSpecSeries Cat K D Kt letters decs PM kind op := by
  intro x r d hH hA hI hT hR r' hop
  have hs := hMS x r d hH hA
  rw [hop] at hs
  have hrun := hH.1
  have hrun' := hs.1.1
  have hP' := (hMP x r d hH hA hI hT hR r' hop).1
  obtain ⟨hpre, hO⟩ := hMO x r d hH hA ⟨hI.1, hI.2.1, hI.2.2.1⟩ hT hR r' hop
  refine Record.RunRow.of_step ⟨hpre, ?_⟩
  exact Record.RunSeriesBelow.of_occ hFC hrun.backward hrun'.backward le_rfl hpre hI.1.runs hP'.runs
    (Record.occLetters_of hrun.keysNodup hrun.treesBelow) (Record.occLetters_of hrun'.keysNodup hrun'.treesBelow)
    (Record.OldOccs.of_back hP'.runs hpre.length_le hO)

end SymPlGH.Paper.Section14Record
