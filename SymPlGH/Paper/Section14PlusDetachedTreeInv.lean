module

public import SymPlGH.Paper.Section14PlusDetachedSubInv

/-!
# The invariant of every subtree of a detached tree (Section 14.10, Lemma 14.47)

The invariant of a subtree of a detached tree (`Record.DetSubInv`) and of the further subtrees at an equality tensor
(`Record.DetForestInv`) holds for every subtree, by induction over the tree, from its levels: a listed readout without
absorbed crossings, a listed readout with one more absorbed crossing from the readout with one fewer, a crossing from
the subtree below, an equality tensor from its further subtrees, and the further subtrees from the first and the rest
(`Record.detSubInv_of_levels`, `Record.detForestInv_of_levels`). A corner and an empty forest have no disc.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐒𝐮𝐛" => Record.DetSubInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr
local notation "𝐅𝐨𝐫" => Record.DetForestInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr

/-- **A corner has no disc.** -/
theorem Record.detSubInv_corner (i : ℕ) (s : Bool) (c j oT : ℕ) (G : List ℕ) : 𝐒𝐮𝐛 i s (.corner c) j oT G := by
  intro tm jt D jd _ hD
  simp [detTree] at hD

/-- **An empty forest has no disc.** -/
theorem Record.detForestInv_nil (i : ℕ) (s : Bool) (j oT : ℕ) (G : List ℕ) : 𝐅𝐨𝐫 i s .nil j oT G := by
  intro tm jt D jd _ hD
  simp [detForest] at hD

/-- **A listed readout with a string that does not split has no expansion.** -/
theorem Record.detSubInv_readout_none (i : ℕ) (s : Bool) (a k p dd j oT : ℕ) (G : List ℕ)
    (hx : readoutSplit r.program p = none) : 𝐒𝐮𝐛 i s (.readout a k p (dd + 1)) j oT G := by
  intro tm jt D jd htm _
  simp [PlusCatalogue.treeMap, PlusCatalogue.readoutMap, hx] at htm

variable (i : ℕ) (s : Bool)

/-- **The listed readouts**, with any number of absorbed crossings, from the two levels of a readout. -/
theorem Record.detSubInv_readout_of_levels
    (hread0 : ∀ a k p j oT G, 𝐒𝐮𝐛 i s (.readout a k p 0) j oT G)
    (hreadS : ∀ a k p dd j oT G (xz : ℕ × ℕ), readoutSplit r.program p = some xz →
      𝐒𝐮𝐛 i s (.readout a k xz.2 dd) j (oT + 16) (innerGaps (oflat Cat r.program xz.1 true).length G) →
      𝐒𝐮𝐛 i s (.readout a k p (dd + 1)) j oT G) :
    ∀ dd a k p j oT G, 𝐒𝐮𝐛 i s (.readout a k p dd) j oT G
  | 0, a, k, p, j, oT, G => hread0 a k p j oT G
  | dd + 1, a, k, p, j, oT, G => by
      rcases hx : readoutSplit r.program p with _ | xz
      · exact Record.detSubInv_readout_none i s a k p dd j oT G hx
      · exact hreadS a k p dd j oT G xz hx
          (Record.detSubInv_readout_of_levels hread0 hreadS dd a k xz.2 j _ _)

mutual
/-- **The induction over a detached tree**: from its levels, the invariant of every subtree, at every counter, leaf
and list of positions of cups. -/
theorem Record.detSubInv_of_levels
    (hread0 : ∀ a k p j oT G, 𝐒𝐮𝐛 i s (.readout a k p 0) j oT G)
    (hreadS : ∀ a k p dd j oT G (xz : ℕ × ℕ), readoutSplit r.program p = some xz →
      𝐒𝐮𝐛 i s (.readout a k xz.2 dd) j (oT + 16) (innerGaps (oflat Cat r.program xz.1 true).length G) →
      𝐒𝐮𝐛 i s (.readout a k p (dd + 1)) j oT G)
    (hcross : ∀ a p inv c j oT G,
      𝐒𝐮𝐛 i s c j (oT + 16) (innerGaps (oflat Cat r.program p (!inv)).length G) →
      𝐒𝐮𝐛 i s (.crossing a p inv c) j oT G)
    (hequal : ∀ cs j oT G, 𝐅𝐨𝐫 i s cs j oT G → 𝐒𝐮𝐛 i s (.equality cs) j oT G)
    (hsingle : ∀ t j oT G, 𝐒𝐮𝐛 i s t j oT G → 𝐅𝐨𝐫 i s (.cons t .nil) j oT G)
    (hcons : ∀ t rest j oT G,
      𝐅𝐨𝐫 i s rest (((Cat.treeMap r.program (rleg) i s t (j + 1)).map Prod.snd).getD 0) (oT + 6) G →
      𝐒𝐮𝐛 i s t (j + 1) (oT + 6 + ((Cat.forestMap r.program (rleg) i s rest
          (((Cat.treeMap r.program (rleg) i s t (j + 1)).map Prod.snd).getD 0)).map
            (leafCount ∘ Prod.fst)).getD 0)
        (innerGaps (dualItemsLen Cat r.program rest.items) G) →
      rest ≠ .nil → 𝐅𝐨𝐫 i s (.cons t rest) j oT G) :
    ∀ (t : RTree) (j oT : ℕ) (G : List ℕ), 𝐒𝐮𝐛 i s t j oT G
  | .equality cs, j, oT, G =>
      hequal cs j oT G (Record.detForestInv_of_levels hread0 hreadS hcross hequal hsingle hcons cs j oT G)
  | .crossing a p inv c, j, oT, G =>
      hcross a p inv c j oT G (Record.detSubInv_of_levels hread0 hreadS hcross hequal hsingle hcons c j _ _)
  | .readout a k p dd, j, oT, G => Record.detSubInv_readout_of_levels i s hread0 hreadS dd a k p j oT G
  | .corner c, j, oT, G => Record.detSubInv_corner i s c j oT G

/-- The same for the further subtrees at an equality tensor. -/
theorem Record.detForestInv_of_levels
    (hread0 : ∀ a k p j oT G, 𝐒𝐮𝐛 i s (.readout a k p 0) j oT G)
    (hreadS : ∀ a k p dd j oT G (xz : ℕ × ℕ), readoutSplit r.program p = some xz →
      𝐒𝐮𝐛 i s (.readout a k xz.2 dd) j (oT + 16) (innerGaps (oflat Cat r.program xz.1 true).length G) →
      𝐒𝐮𝐛 i s (.readout a k p (dd + 1)) j oT G)
    (hcross : ∀ a p inv c j oT G,
      𝐒𝐮𝐛 i s c j (oT + 16) (innerGaps (oflat Cat r.program p (!inv)).length G) →
      𝐒𝐮𝐛 i s (.crossing a p inv c) j oT G)
    (hequal : ∀ cs j oT G, 𝐅𝐨𝐫 i s cs j oT G → 𝐒𝐮𝐛 i s (.equality cs) j oT G)
    (hsingle : ∀ t j oT G, 𝐒𝐮𝐛 i s t j oT G → 𝐅𝐨𝐫 i s (.cons t .nil) j oT G)
    (hcons : ∀ t rest j oT G,
      𝐅𝐨𝐫 i s rest (((Cat.treeMap r.program (rleg) i s t (j + 1)).map Prod.snd).getD 0) (oT + 6) G →
      𝐒𝐮𝐛 i s t (j + 1) (oT + 6 + ((Cat.forestMap r.program (rleg) i s rest
          (((Cat.treeMap r.program (rleg) i s t (j + 1)).map Prod.snd).getD 0)).map
            (leafCount ∘ Prod.fst)).getD 0)
        (innerGaps (dualItemsLen Cat r.program rest.items) G) →
      rest ≠ .nil → 𝐅𝐨𝐫 i s (.cons t rest) j oT G) :
    ∀ (cs : RForest) (j oT : ℕ) (G : List ℕ), 𝐅𝐨𝐫 i s cs j oT G
  | .nil, j, oT, G => Record.detForestInv_nil i s j oT G
  | .cons t .nil, j, oT, G =>
      hsingle t j oT G (Record.detSubInv_of_levels hread0 hreadS hcross hequal hsingle hcons t j oT G)
  | .cons t (.cons t' rest), j, oT, G =>
      hcons t (.cons t' rest) j oT G
        (Record.detForestInv_of_levels hread0 hreadS hcross hequal hsingle hcons (.cons t' rest) _ _ G)
        (Record.detSubInv_of_levels hread0 hreadS hcross hequal hsingle hcons t (j + 1) _ _)
        (by simp)
end

end SymPlGH.Paper.Section14Record
