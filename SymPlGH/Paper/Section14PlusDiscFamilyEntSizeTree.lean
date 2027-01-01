module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeBase

/-! # Counting bends and wraps in a detached tree -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)


theorem strCount_crossWraps (s : Bool) (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)) :
    strCount (crossWraps Cat r.program s rs D).family = rs.length + strCount D.family := by
  induction rs with
  | nil => simp [crossWraps]
  | cons q rs ih =>
    simp [crossWraps, crossWrap, Disc.family, strCount, List.countP_map,
      Disc.str, Function.comp_def] at ih ⊢
    omega

theorem famSized_crossWraps (s : Bool) (o i : ℕ) (b : Bool) (cuts : List ℕ) {D : Disc Letter (Piece P)}
    {es : List GeomEntry} (h : FamSized D.family es) :
    FamSized (crossWraps Cat r.program s (refsCut Cat r.program (i + 1) i b cuts) D).family
      (crossWrapsE Cat r o i b cuts ++ prefE (p36WrapSteps (refsCut Cat r.program (i + 1) i b cuts).length) es) := by
  unfold FamSized at h ⊢
  rw [strCount_crossWraps, h]
  simp [crossWrapsE, prefE]

theorem detRead_size (i : ℕ) (s : Bool) (k : ℕ) : ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)),
    detRead Cat r.program leg i s k d p j G = some D → ∀ o, FamSized D.family (Record.detReadE Cat K r k d p o G)
  | 0, p, j, G, D, hD, o => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨x, _, rfl⟩ := hD
      simp [FamSized, strCount, readDisc0, Disc.family, Body.family, Disc.str, Record.detReadE]
  | d + 1, p, j, G, D, hD, o => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, hxz, D', hD', rfl⟩ := hD
      simp only [Record.detReadE, hxz]
      exact famSized_crossWraps Cat r s _ _ _ _ (detRead_size i s k d _ _ _ D' hD' _)

mutual
theorem detTree_size (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ) (G : List ℕ) (dc : Disc Letter (Piece P) × ℕ),
    detTree Cat r.program leg i s t j G = some dc → ∀ j' o, FamSized dc.1.family (Record.detTreeE Cat K r i s t j' o G)
  | .equality cs, j, G, dc, h, j', o => by
      simp only [detTree] at h
      simp only [Record.detTreeE]
      exact detForest_size i s cs j G dc h j' o
  | .crossing _ p inv c, j, G, dc, h, j', o => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨dc', h', rfl⟩ := h
      simp only [Record.detTreeE]
      exact famSized_crossWraps Cat r s _ _ _ _ (detTree_size i s c j _ dc' h' j' _)
  | .readout _ k p d, j, G, dc, h, j', o => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨D, h', rfl⟩ := h
      simp only [Record.detTreeE]
      exact detRead_size Cat K r leg i s k d p j G D h' o
  | .corner _, j, G, dc, h, j', o => by simp [detTree] at h

theorem detForest_size (i : ℕ) (s : Bool) : ∀ (ts : RForest) (j : ℕ) (G : List ℕ) (dc : Disc Letter (Piece P) × ℕ),
    detForest Cat r.program leg i s ts j G = some dc →
      ∀ j' o, FamSized dc.1.family (Record.detForestE Cat K r i s ts j' o G)
  | .nil, j, G, dc, h, j', o => by simp [detForest] at h
  | .cons t .nil, j, G, dc, h, j', o => by
      simp only [detForest] at h
      simp only [Record.detForestE]
      exact detTree_size i s t j G dc h j' o
  | .cons t (.cons t' ts), j, G, dc, h, j', o => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, _, tj, htj, rj, hrj, rfl⟩ := h
      simp only [Record.detForestE]
      have hR := detForest_size i s (.cons t' ts) _ G rj hrj
        (((Cat.treeMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
          i s t (j' + 1)).map Prod.snd).getD 0) (o + 6)
      have hT := detTree_size i s t (j + 1) _ tj htj (j' + 1)
        (o + 6 + ((Cat.forestMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
          i s (.cons t' ts) (((Cat.treeMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r)
            (Record.runStarts Cat K r)) i s t (j' + 1)).map Prod.snd).getD 0)).map fun x => leafCount x.1).getD 0)
      have hf : (eqDisc Cat r.program s dup rj.1 tj.1).family =
          (eqDisc Cat r.program s dup rj.1 tj.1, []) ::
            ((rj.1.family.map fun e => (e.1, [Step.compR, Step.tens_l] ++ e.2)) ++
              tj.1.family.map fun e => (e.1, [Step.compR, Step.tens_r, Step.tens_l] ++ e.2)) := by
        simp [eqDisc, Disc.family, Body.family, Function.comp_def]
      rw [hf]
      exact famSized_cons_none rfl (famSized_append (famSized_prefE hR _) (famSized_prefE hT _))
end


end SymPlGH.Paper.Section14Composite
