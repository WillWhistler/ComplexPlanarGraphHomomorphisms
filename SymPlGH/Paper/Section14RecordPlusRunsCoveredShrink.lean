module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCovered

/-!
# A node covered over an extended program is covered over the old one (proof of Lemma 14.23)

An old node of the expressions reads only the words of old nodes, the kit reads its detached tree through the old
nodes, and the readout leaves of its tree keep their splittings; so a node below the old program that is covered over
an extended program is covered over the old program (`PlusCatalogue.nodeCovered_shrink`), and a record whose program
is extended with its expressions kept is covered as soon as the extended record is (`Record.covered_shrink`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) {ws ws' : WordProgram}

theorem readoutCovered_shrink (h : Cat.ProgExt ws ws') (s : Bool) (k : ℕ) :
    ∀ (d p : ℕ), p < ws.length → Cat.ReadoutCovered ws' s k d p → Cat.ReadoutCovered ws s k d p
  | 0, p, hp, ⟨h1, h2⟩ => ⟨h1, by rw [← h.word p hp]; exact h2⟩
  | d + 1, p, hp, ⟨x, z, hs, _, hw, hr⟩ => by
      rw [readoutSplit_ext h p hp] at hs
      obtain ⟨hxp, hzp⟩ := readoutSplit_kids_lt h.back p hp hs
      refine ⟨x, z, hs, by omega, ?_, readoutCovered_shrink h s k d z (by omega) hr⟩
      rw [← h.word p hp, ← h.word x (by omega), ← h.word z (by omega)]; exact hw

mutual
theorem treeCovered_shrink (h : Cat.ProgExt ws ws') (s : Bool) :
    ∀ t : RTree, t.NodesBelow ws.length → Cat.TreeCovered ws' s t → Cat.TreeCovered ws s t
  | .equality cs, hb, hc => by
      simp only [TreeCovered] at hc ⊢; exact forestCovered_shrink h s cs hb hc
  | .crossing _ p _ c, hb, hc => by
      simp only [TreeCovered] at hc ⊢; exact ⟨hb.1, treeCovered_shrink h s c hb.2 hc.2⟩
  | .readout _ k p d, hb, hc => by
      simp only [TreeCovered] at hc ⊢
      have hp : p < ws.length := hb
      exact ⟨hp, readoutCovered_shrink Cat h s k d p hp hc.2⟩
  | .corner _, _, hc => by simp only [TreeCovered] at hc

theorem forestCovered_shrink (h : Cat.ProgExt ws ws') (s : Bool) :
    ∀ cs : RForest, cs.NodesBelow ws.length → Cat.ForestCovered ws' s cs → Cat.ForestCovered ws s cs
  | .nil, _, hc => by simp only [ForestCovered] at hc
  | .cons t .nil, hb, hc => by
      simp only [ForestCovered] at hc ⊢; exact treeCovered_shrink h s t hb.1 hc
  | .cons t (.cons t' rest), hb, hc => by
      simp only [ForestCovered] at hc ⊢
      exact ⟨hc.1, treeCovered_shrink h s t hb.1 hc.2.1, forestCovered_shrink h s (.cons t' rest) hb.2 hc.2.2⟩
end

/-- **A node below the old program, covered over an extended program, is covered over the old one.** -/
theorem nodeCovered_shrink (h : Cat.ProgExt ws ws') (K : RecordKit) (hK : K.DetachedLocal) (e : ENode)
    (hb : e.NodesBelow ws.length) (hc : Cat.NodeCovered ws' K e) : Cat.NodeCovered ws K e := by
  cases e with
  | fixed t s g => simp only [NodeCovered] at hc ⊢; rw [← h.legWord s hb.1, ← h.legWord g hb.2]; exact hc
  | fixedMap t s g => simp only [NodeCovered] at hc ⊢; rw [← h.legWord s hb.1, ← h.legWord g hb.2]; exact hc
  | transport p w inv =>
      simp only [NodeCovered] at hc ⊢
      have hp : p < ws.length := hb
      rw [h.word p hp] at hc
      exact ⟨hp, hc.2⟩
  | detached t w =>
      obtain ⟨more, rfl⟩ := h.more
      simp only [NodeCovered] at hc ⊢
      rw [hK t ws more w h.back hb] at hc
      obtain ⟨m, h1, h2, h3, h4, h5⟩ := hc
      exact ⟨m, h1, h2, h3, h4, treeCovered_shrink Cat ⟨h.flat, ⟨more, rfl⟩, h.back⟩ _ t hb h5⟩
  | cup p => exact hb
  | ident p => exact hb
  | placeCup p _ _ => exact hb
  | close _ _ p => exact hb
  | juxt _ _ => trivial
  | rotate _ _ => trivial
  | apply _ _ => trivial
  | scalar _ _ => trivial
  | mtensor _ _ => trivial
  | mcomp _ _ => trivial
  | bend _ _ => trivial
  | rotMap _ _ _ _ => exact hc

end PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A record is covered when the record with an extended program and the same expressions is.** -/
theorem Record.covered_shrink (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r r' : Record}
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hp : ∃ more, r'.program = r.program ++ more) (he : r'.exprs = r.exprs) (hc : r'.Covered Cat K) :
    r.Covered Cat K := by
  obtain ⟨more, hm⟩ := hp
  have hX : Cat.ProgExt r.program r'.program := ⟨by rw [hm]; exact hCat r.program more hB, ⟨more, hm⟩, hB⟩
  intro e hin
  exact PlusCatalogue.nodeCovered_shrink Cat hX K hK e (hbelow e hin) (hc e (he ▸ hin))

end SymPlGH.Paper.Section14Record
