module

public import SymPlGH.Paper.Section14PlusDetachedTreeInv
public import SymPlGH.Paper.Section14PlusDetachedEqLevel
public import SymPlGH.Paper.Section14PlusDetachedReadoutBase
public import SymPlGH.Paper.Section14PlusDetachedCrossInv
public import SymPlGH.Paper.Section14RecordPlusValueTrees

/-!
# The invariant of every subtree of a detached tree (Section 14.10, Lemma 14.47)

Every subtree of a detached tree whose nodes lie in the program has its invariant (`Record.detSubInv_all`): by the
induction over the tree (`Record.detSubInv_of_levelsB`, the nodes of the strings of the absorbed crossings lying
below their readouts in a backward program), from the listed readouts without absorbed crossings, the absorbed
crossings, the crossings and the equality tensors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐒𝐮𝐛" => Record.DetSubInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr
local notation "𝐅𝐨𝐫" => Record.DetForestInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr

variable (i : ℕ) (s : Bool)

/-- **The listed readouts of nodes of a backward program**, from the two levels of a readout. -/
theorem Record.detSubInv_readout_of_levelsB (hB : Backward r.program)
    (hread0 : ∀ a k p j oT G, p < r.program.length → 𝐒𝐮𝐛 i s (.readout a k p 0) j oT G)
    (hreadS : ∀ a k p dd j oT G (xz : ℕ × ℕ), readoutSplit r.program p = some xz →
      𝐒𝐮𝐛 i s (.readout a k xz.2 dd) j (oT + 16) (innerGaps (oflat Cat r.program xz.1 true).length G) →
      𝐒𝐮𝐛 i s (.readout a k p (dd + 1)) j oT G) :
    ∀ dd a k p j oT G, p < r.program.length → 𝐒𝐮𝐛 i s (.readout a k p dd) j oT G
  | 0, a, k, p, j, oT, G, hp => hread0 a k p j oT G hp
  | dd + 1, a, k, p, j, oT, G, _ => by
      rcases hx : readoutSplit r.program p with _ | xz
      · exact Record.detSubInv_readout_none i s a k p dd j oT G hx
      · exact hreadS a k p dd j oT G xz hx
          (Record.detSubInv_readout_of_levelsB hB hread0 hreadS dd a k xz.2 j _ _ (readoutSplit_lt hB hx).2.2)

mutual
/-- **The induction over a detached tree whose nodes lie in the program.** -/
theorem Record.detSubInv_of_levelsB (hB : Backward r.program)
    (hread0 : ∀ a k p j oT G, p < r.program.length → 𝐒𝐮𝐛 i s (.readout a k p 0) j oT G)
    (hreadS : ∀ a k p dd j oT G (xz : ℕ × ℕ), readoutSplit r.program p = some xz →
      𝐒𝐮𝐛 i s (.readout a k xz.2 dd) j (oT + 16) (innerGaps (oflat Cat r.program xz.1 true).length G) →
      𝐒𝐮𝐛 i s (.readout a k p (dd + 1)) j oT G)
    (hcross : ∀ a p inv c j oT G, p < r.program.length →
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
    ∀ (t : RTree), t.NodesBelow r.program.length → ∀ (j oT : ℕ) (G : List ℕ), 𝐒𝐮𝐛 i s t j oT G
  | .equality cs, h, j, oT, G =>
      hequal cs j oT G (Record.detForestInv_of_levelsB hB hread0 hreadS hcross hequal hsingle hcons cs h j oT G)
  | .crossing a p inv c, h, j, oT, G =>
      hcross a p inv c j oT G h.1
        (Record.detSubInv_of_levelsB hB hread0 hreadS hcross hequal hsingle hcons c h.2 j _ _)
  | .readout a k p dd, h, j, oT, G => Record.detSubInv_readout_of_levelsB i s hB hread0 hreadS dd a k p j oT G h
  | .corner c, _, j, oT, G => Record.detSubInv_corner i s c j oT G

/-- The same for the further subtrees at an equality tensor. -/
theorem Record.detForestInv_of_levelsB (hB : Backward r.program)
    (hread0 : ∀ a k p j oT G, p < r.program.length → 𝐒𝐮𝐛 i s (.readout a k p 0) j oT G)
    (hreadS : ∀ a k p dd j oT G (xz : ℕ × ℕ), readoutSplit r.program p = some xz →
      𝐒𝐮𝐛 i s (.readout a k xz.2 dd) j (oT + 16) (innerGaps (oflat Cat r.program xz.1 true).length G) →
      𝐒𝐮𝐛 i s (.readout a k p (dd + 1)) j oT G)
    (hcross : ∀ a p inv c j oT G, p < r.program.length →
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
    ∀ (cs : RForest), cs.NodesBelow r.program.length → ∀ (j oT : ℕ) (G : List ℕ), 𝐅𝐨𝐫 i s cs j oT G
  | .nil, _, j, oT, G => Record.detForestInv_nil i s j oT G
  | .cons t .nil, h, j, oT, G =>
      hsingle t j oT G (Record.detSubInv_of_levelsB hB hread0 hreadS hcross hequal hsingle hcons t h.1 j oT G)
  | .cons t (.cons t' rest), h, j, oT, G =>
      hcons t (.cons t' rest) j oT G
        (Record.detForestInv_of_levelsB hB hread0 hreadS hcross hequal hsingle hcons (.cons t' rest) h.2 _ _ G)
        (Record.detSubInv_of_levelsB hB hread0 hreadS hcross hequal hsingle hcons t h.1 (j + 1) _ _)
        (by simp)
end

variable {i s} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

/-- **The invariant of every subtree of a detached tree whose nodes lie in the program**, from the common facts. -/
theorem Record.detSubInv_all (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) (hX : X = P.X)
    (hinP : inProgram = inPC T X 𝐖) (houtP : outP = outPC T X 𝐖) (hpass : passes = plusPasses 𝐖)
    (hW : Cat.WordsListed r.program)
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet (𝐖) (Record.plusD Cat K r) 0 x)
    (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X 𝐖 (𝐅 C) ∧ ∀ o', (runTgt 𝐖 (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T X 𝐖 (flatten Cat r.program (.ident [])))
    (hv : Δr.Valid 𝐊) (hd : PartsDen Cat r.program (Δr.term 𝐊)) (hB : Backward r.program) :
    ∀ (t : RTree), t.NodesBelow r.program.length → ∀ (j oT : ℕ) (G : List ℕ), 𝐒𝐮𝐛 i s t j oT G := by
  have hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v) := by
    intro b o p u v; rw [hmap1]; exact extMapOne_eq
  refine Record.detSubInv_of_levelsB i s hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro a k p j oT G hp
    exact Record.detSubInv_readout0 hact hone hσ hσc hX hinP houtP hpass hU hleg hext hap hmap1 hcup he0 hd hp
  · intro a k p dd j oT G xz hx h
    exact Record.detSubInv_readoutSucc hX hinP houtP hpass hact hone hσ hW hcup he0 hv hd hU hUl hext hap hg hB hx h
  · intro a p inv c j oT G hp h
    exact Record.detSubInv_crossing hX hinP houtP hpass hact hone hσ hW hcup he0 hv hd hU hUl hext hap hg hB hp h
  · intro cs j oT G h
    exact Record.detSubInv_equality h
  · intro t j oT G h
    exact Record.detForestInv_single h
  · intro t rest j oT G hrest ht hne
    subst hpass
    exact Record.detForestInv_cons hact hone hσ hσc hX hinP houtP hU hleg hcup he0 hv hd hrest ht hne

end SymPlGH.Paper.Section14Record
