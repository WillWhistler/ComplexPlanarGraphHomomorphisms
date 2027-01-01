module

public import SymPlGH.Paper.Section14PlusXcnBase

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- Each geometric entry is accounted for by a band row at its cup or by
the letter entries of a crossing. -/
def CrossLetterPack (gs : List GeomEntry) (E : List LetterEntry) (cs : List CupRow) : Prop :=
  ∀ e ∈ gs, (∃ c ∈ cs, c.1 = e.1 ∨ c.1 = e.1 ++ [Step.compL, Step.tens_r]) ∨ CrossLetterBound Cat K r e E

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- The two lists of the node, whenever the corresponding part exists. -/
def Record.XcnAt (i o : ℕ) : Prop :=
  (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
    CrossLetterPack Cat K r (Record.wrapEs' Cat K r leg cands i o).1
      (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) i o).1
      (Record.bandRows Cat K r leg cands i o).1) ∧
  (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
    CrossLetterPack Cat K r (Record.wrapEs' Cat K r leg cands i o).2
      (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) i o).2.1
      (Record.bandRows Cat K r leg cands i o).2)

variable {Cat K r} {E E' : List LetterEntry} {gs gs' : List GeomEntry} {cs cs' : List CupRow}

theorem CrossLetterPack.empty : CrossLetterPack Cat K r [] E cs := by simp [CrossLetterPack]

theorem CrossLetterPack.all (h : ∀ e ∈ gs, CrossLetterBound Cat K r e E) :
    CrossLetterPack Cat K r gs E cs := fun e he => Or.inr (h e he)

theorem CrossLetterPack.mono (h : CrossLetterPack Cat K r gs E cs)
    (hE : ∀ v ∈ E, v ∈ E') : CrossLetterPack Cat K r gs E' cs := by
  intro e he
  exact (h e he).imp_right (fun ht => ht.mono hE)

theorem CrossLetterPack.pref (h : CrossLetterPack Cat K r gs E cs) (pre : List Step) :
    CrossLetterPack Cat K r (prefE pre gs) (prefL pre E) (cupPrefR pre cs) := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  rcases h a ha with ⟨c,hc,hp⟩ | hc
  · refine Or.inl ⟨(pre ++ c.1, c.2), List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
    rcases hp with hp | hp
    · exact Or.inl (congrArg (pre ++ ·) hp)
    · exact Or.inr (by simp only [hp, List.append_assoc])
  · exact Or.inr (hc.pref pre)

theorem CrossLetterPack.append (h : CrossLetterPack Cat K r gs E cs)
    (h' : CrossLetterPack Cat K r gs' E' cs') :
    CrossLetterPack Cat K r (gs ++ gs') (E ++ E') (cs ++ cs') := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases h e he with ⟨c,hc,hp⟩ | hc
    · exact Or.inl ⟨c, List.mem_append_left _ hc, hp⟩
    · exact Or.inr (hc.mono (fun _ => List.mem_append_left _))
  · rcases h' e he with ⟨c,hc,hp⟩ | hc
    · exact Or.inl ⟨c, List.mem_append_right _ hc, hp⟩
    · exact Or.inr (hc.mono (fun _ => List.mem_append_right _))


end SymPlGH.Paper.Section14Composite
