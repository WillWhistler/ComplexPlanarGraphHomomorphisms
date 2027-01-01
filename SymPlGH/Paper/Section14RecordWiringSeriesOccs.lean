module

public import SymPlGH.Paper.Section14RecordWiringSeriesKinds
public import SymPlGH.Paper.Section14RecordWiringSeriesClearVertex
public import SymPlGH.Paper.Section14RecordPlusRunsSameDiagramM

/-!
# The occurrences of the old nodes go back along a growth of the program and a subdivision (Lemma 14.39 (b))

A subdivision whose old nodes contain those below `N`
(`Record.RunSub.oldOccBack`) and the clearing of a vertex (`clearVertex_oldOccBack`) send every occurrence of an old
node back to an occurrence of the same letter of the node, and keep the shared old leaves shared
(`Record.OldOccBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Blocks

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ}

/-- **An occurrence letter goes back with its block**: when every occurrence (block) of the node at `Q` in `E` gives
one in `E'`, every occurrence letter of the letter `p` of the node in `E` gives one in `E'`. -/
theorem occLetter_of_blocks {S : CouponSignature n} {W : WordProgram} {E E' : CExpr S} {Q p : ℕ} {x : ℕ × ℕ}
    (hb : ∀ B, OccAt W E Q B → ∃ B', OccAt W E' Q B') (hx : OccLetter W E Q p x) : ∃ y, OccLetter W E' Q p y := by
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hx
  obtain ⟨B', hB'⟩ := hb B hB
  exact ⟨_, (occLetter_iff _ _ _ _ _).mpr ⟨hp, B', hB', rfl⟩⟩

end Blocks

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **A subdivision whose old nodes include those below `N` sends the old occurrences back.** -/
theorem Record.RunSub.oldOccBack {r r' : Record} {back fwd : WPos → WPos} {bBack bFwd : ℕ → WBlock → WBlock}
    {Old : ℕ → Prop} (h : Record.RunSub Cat K r r' back fwd bBack bFwd Old) {N : ℕ} (hold : ∀ q < N, Old q) :
    Record.OldOccBack Cat K N r r' :=
  ⟨fun q hq _ p x hx => by
    obtain ⟨x', -, hx'⟩ := h.occ' q (hold q hq) p x hx
    exact ⟨_, hx'⟩, fun q hq hs => (h.shared q (hold q hq)).mpr hs⟩

variable (Cat K)

/-- **The clearing of a vertex writes its program after the one before and sends the old occurrences back**
(Lemma 14.39 (b)), under the hypotheses of `plusInv_clearVertex_of`, below any bound up to the length of the
program. -/
theorem clearVertex_oldOccBack (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hF : Cat.FlatCat)
    (hK : K.DetachedLocal) {Kt : OpenKit} {letters : List ℕ} {r : Record} {x : ℕ} (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hS' : StageInv K letters (r.clearVertex x))
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: (r.clearVertex x).program ∧ Record.OldOccBack Cat K N r (r.clearVertex x) := by
  rcases clearVertex_parts Cat K htr hWL hOW hCat hNew hF hK hs hS hfs hS' hP hFC with
    e | ⟨E, -, hpg, back, fwd, bBack, bFwd, hsub⟩
  · rw [e]
    exact ⟨List.prefix_refl _, Record.OldOccBack.refl N r⟩
  · refine ⟨by rw [hpg]; exact E.prefix, (E.oldOccBack hN).trans (hsub.oldOccBack fun q hq => by omega)⟩

/-! ## The occurrences alone -/

variable {Cat K}

variable (Cat K) in
/-- **The occurrences of the old nodes go back** from `r` to `r'`: every occurrence in `r'` of a letter of a node
below `N` that is not a shared leaf of `r'` has an occurrence of the same letter of the node in `r`. -/
def Record.OccBack (N : ℕ) (r r' : Record) : Prop :=
  ∀ q < N, ¬ Record.SharedLeaf K r' q → ∀ p x, Record.WOcc Cat K r' q p x → ∃ y, Record.WOcc Cat K r q p y

variable (Cat K) in
/-- **A part of a move keeps the occurrences of the old nodes**: it writes the program of `r'` after that of `r`,
and below any bound up to the length of the program of `r` the old occurrences go back and the shared old leaves
stay shared. -/
def Record.OccsKept (r r' : Record) : Prop :=
  r.program <+: r'.program ∧ ∀ N ≤ r.program.length, Record.OldOccBack Cat K N r r'

namespace Record.OccBack

theorem refl (N : ℕ) (r : Record) : Record.OccBack Cat K N r r := fun _ _ _ _ x hx => ⟨x, hx⟩

/-- Through a record keeping the runs of the diagram the old occurrences go back: a shared leaf there has no
occurrence. -/
theorem trans {N : ℕ} {r s r' : Record} (h₁ : Record.OccBack Cat K N r s) (h₂ : Record.OccBack Cat K N s r')
    (hs : PlusRunInvW Cat K s) (hN : N ≤ s.program.length) : Record.OccBack Cat K N r r' := by
  intro q hq hsh p x hx
  obtain ⟨y, hy⟩ := h₂ q hq hsh p x hx
  by_cases hq' : Record.SharedLeaf K s q
  · exact absurd hy (hs.sharedNoOcc q (by omega) hq' p y)
  · exact h₁ q hq hq' p y hy

theorem mono {N N' : ℕ} {r r' : Record} (h : Record.OccBack Cat K N r r') (hN : N' ≤ N) :
    Record.OccBack Cat K N' r r' := fun q hq => h q (by omega)

end Record.OccBack

theorem Record.OldOccBack.occBack {N : ℕ} {r r' : Record} (h : Record.OldOccBack Cat K N r r') :
    Record.OccBack Cat K N r r' := h.1

/-- **The same diagram, the trees in any order**: the old occurrences go back. -/
theorem Record.SameDiagramM.occBack {r r' : Record} (h : Record.SameDiagramM Cat K r r') (N : ℕ) :
    Record.OccBack Cat K N r r' := fun _ _ _ p x hx => ⟨x, by rw [h.wOccM] at hx; exact hx⟩

/-- **The same diagram**: the old occurrences go back. -/
theorem Record.SameDiagram.occBack {r r' : Record} (h : Record.SameDiagram Cat K r r') (N : ℕ) :
    Record.OccBack Cat K N r r' := fun _ _ _ p x hx => ⟨x, by rw [h.wOcc] at hx; exact hx⟩

namespace Record.OccsKept

theorem refl (r : Record) : Record.OccsKept Cat K r r :=
  ⟨List.prefix_refl _, fun N _ => Record.OldOccBack.refl N r⟩

theorem of_eq {r r' : Record} (e : r' = r) : Record.OccsKept Cat K r r' := by rw [e]; exact refl r

theorem trans {r s r' : Record} (h₁ : Record.OccsKept Cat K r s) (h₂ : Record.OccsKept Cat K s r') :
    Record.OccsKept Cat K r r' :=
  ⟨h₁.1.trans h₂.1, fun N hN => (h₁.2 N hN).trans (h₂.2 N (hN.trans h₁.1.length_le))⟩

/-- **From the occurrences and the shared leaves**: a part of a move writing its program after the one before,
whose old occurrences go back below the length of the program and whose shared old leaves stay shared. -/
theorem of_occBack {r r' : Record} (hpre : r.program <+: r'.program)
    (hA : Record.OccBack Cat K r.program.length r r')
    (hsh : ∀ q < r.program.length, Record.SharedLeaf K r q → Record.SharedLeaf K r' q) :
    Record.OccsKept Cat K r r' :=
  ⟨hpre, fun N hN => ⟨hA.mono hN, fun q hq => hsh q (by omega)⟩⟩

end Record.OccsKept

end SymPlGH.Paper.Section14Record
