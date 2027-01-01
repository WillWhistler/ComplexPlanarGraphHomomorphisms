module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtend
public import SymPlGH.Paper.Section14RecordNormRec
public import SymPlGH.Paper.Section14RecordMoveM2InvProgram

/-!
# The catalogue covers the extended record

An old node of the expressions stays covered by the catalogue when nodes are appended to the program
(`nodeCovered_extend`): it reads only the words of old nodes, the kit reads its detached tree through the old nodes,
and the readout leaves of its tree keep their splittings. After the contraction the new nodes are cups placed on
nodes of the new program, so the record after the contraction is covered (`m2Op_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) {ws ws' : WordProgram}

theorem readoutCovered_ext (h : Cat.ProgExt ws ws') (s : Bool) (k : ℕ) :
    ∀ (d p : ℕ), p < ws.length → Cat.ReadoutCovered ws s k d p → Cat.ReadoutCovered ws' s k d p
  | 0, p, hp, ⟨h1, h2⟩ => ⟨h1, by rw [h.word p hp]; exact h2⟩
  | d + 1, p, hp, ⟨x, z, hs, hx, hw, hr⟩ => by
      obtain ⟨hxp, hzp⟩ := readoutSplit_kids_lt h.back p hp hs
      refine ⟨x, z, by rw [readoutSplit_ext h p hp]; exact hs, h.lt x hx, ?_, ?_⟩
      · rw [h.word p hp, h.word x hx, h.word z (by omega)]; exact hw
      · exact readoutCovered_ext h s k d z (by omega) hr

mutual
theorem treeCovered_ext (h : Cat.ProgExt ws ws') (s : Bool) :
    ∀ t : RTree, t.NodesBelow ws.length → Cat.TreeCovered ws s t → Cat.TreeCovered ws' s t
  | .equality cs, hb, hc => by
      simp only [TreeCovered] at hc ⊢; exact forestCovered_ext h s cs hb hc
  | .crossing _ p _ c, hb, hc => by
      simp only [TreeCovered] at hc ⊢; exact ⟨h.lt p hc.1, treeCovered_ext h s c hb.2 hc.2⟩
  | .readout _ k p d, hb, hc => by
      simp only [TreeCovered] at hc ⊢; exact ⟨h.lt p hc.1, readoutCovered_ext Cat h s k d p hc.1 hc.2⟩
  | .corner _, _, hc => by simp only [TreeCovered] at hc

theorem forestCovered_ext (h : Cat.ProgExt ws ws') (s : Bool) :
    ∀ cs : RForest, cs.NodesBelow ws.length → Cat.ForestCovered ws s cs → Cat.ForestCovered ws' s cs
  | .nil, _, hc => by simp only [ForestCovered] at hc
  | .cons t .nil, hb, hc => by
      simp only [ForestCovered] at hc ⊢; exact treeCovered_ext h s t hb.1 hc
  | .cons t (.cons t' rest), hb, hc => by
      simp only [ForestCovered] at hc ⊢
      exact ⟨hc.1, treeCovered_ext h s t hb.1 hc.2.1, forestCovered_ext h s (.cons t' rest) hb.2 hc.2.2⟩
end

/-- **An old node stays covered over an extended program.** -/
theorem nodeCovered_ext (h : Cat.ProgExt ws ws') (K : RecordKit) (hK : K.DetachedLocal) (e : ENode)
    (hb : e.NodesBelow ws.length) (hc : Cat.NodeCovered ws K e) : Cat.NodeCovered ws' K e := by
  cases e with
  | fixed t s g => simp only [NodeCovered] at hc ⊢; rw [h.legWord s hb.1, h.legWord g hb.2]; exact hc
  | fixedMap t s g => simp only [NodeCovered] at hc ⊢; rw [h.legWord s hb.1, h.legWord g hb.2]; exact hc
  | transport p w inv =>
      simp only [NodeCovered] at hc ⊢
      rw [h.word p hb]
      exact ⟨h.lt p hb, hc.2⟩
  | detached t w =>
      obtain ⟨more, rfl⟩ := h.more
      simp only [NodeCovered] at hc ⊢
      rw [hK t ws more w h.back hb]
      obtain ⟨m, h1, h2, h3, h4, h5⟩ := hc
      exact ⟨m, h1, h2, h3, h4, treeCovered_ext Cat ⟨h.flat, ⟨more, rfl⟩, h.back⟩ _ t hb h5⟩
  | cup p => exact h.lt p hc
  | ident p => exact h.lt p hc
  | placeCup p _ _ => exact h.lt p hc
  | close _ _ p => exact h.lt p hc
  | juxt _ _ => trivial
  | rotate _ _ => trivial
  | apply _ _ => trivial
  | scalar _ _ => trivial
  | mtensor _ _ => trivial
  | mcomp _ _ => trivial
  | bend _ _ => trivial
  | rotMap _ _ _ _ => trivial

end PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
/-- The normal forms of a list of trees only append nodes to the program. -/
theorem normList_grow : ∀ (ts : List RTree) (s : WordProgram × ℕ), ∃ more, (normList ts s).2.1.1 = s.1 ++ more
  | [], s => ⟨[], by simp [normList]⟩
  | t :: ts, s => by
      obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
      obtain ⟨m₂, h₂⟩ := normList_grow ts (t.norm s).2.1
      exact ⟨m₁ ++ m₂, by simp only [normList]; rw [h₂, h₁, List.append_assoc]⟩

/-- **The normal form of the trees keeps the record covered**: the expressions stay, the program only grows. -/
theorem normRec_covered (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : RunInv K r)
    (hcov : Record.Covered Cat K r) : Record.Covered Cat K (normRec r) := by
  obtain ⟨more, hm⟩ := normList_grow r.trees (r.program, r.normKey)
  have hP : Cat.ProgExt r.program (normRec r).program := by
    refine ⟨?_, ⟨more, ?_⟩, hI.backward⟩
    · show Cat.FlatExt r.program (normRun r).2.1.1
      unfold normRun; rw [hm]; exact hCat r.program more hI.backward
    · show (normRun r).2.1.1 = r.program ++ more
      unfold normRun; exact hm
  intro e he
  exact PlusCatalogue.nodeCovered_ext Cat hP K hK e (hI.exprsBelow e he) (hcov e he)

end SymPlGH.Paper.Section14Record
