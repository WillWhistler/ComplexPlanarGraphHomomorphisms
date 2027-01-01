module

public import SymPlGH.Paper.Section14PlusDetachedCrossInv
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetCross

/-! # Crossings of branches and readouts. Typed induction steps -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
section Inv

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (U : ℕ × ℕ → Prop)
  (yT yD : List (Fin d)) (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)

variable {s : Bool} {q : ℕ × Bool} {cj : CExpr P.R.signature}

local notation "𝐘d" => ((q.1, !q.2) : ℕ × Bool)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort r.program s false)) (.cup q)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight r.program s false [q]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity q) (.tensor cj (.identity 𝐘d))
local notation "𝐭𝐦" => CExpr.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)

variable {Cat K r leg cands ext extMap T act inProgram outP X U Δr}


local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The invariant of a crossing of the branch** of a detached tree from that of its subtree (Lemma 14.47): the
expansion `(1_A ⊗ cup_Y) ; (crossRight_Y ⊗ 1_{Y^∨}) ; (1_Y ⊗ (c ⊗ 1_{Y^∨}))` is simulated by the wraps by the blocks
of `Y` round the disc of the subtree, after any cups placed later. -/
theorem Record.detSubEnt_crossing (code : RT.Perms ↪ Fin d)
    (hX : X = P.X) (hinP : inProgram = inPC T X (𝐖)) (houtP : outP = outPC T X (𝐖))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hW : Cat.WordsListed r.program)
    (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet (𝐖) (Record.plusD Cat K r) 0 x)
    {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    (hB : Backward r.program) {i : ℕ} {s : Bool} {a p : ℕ} {inv : Bool} {c : RTree} {j oT : ℕ} {G : List ℕ}
    (hp : p < r.program.length)
    (hc : Record.DetSubEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s c j (oT + 16)
      (innerGaps (oflat Cat r.program p (!inv)).length G)) :
    Record.DetSubEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s
      (.crossing a p inv c) j oT G := by
  intro tm jt D jd htm hD
  simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at htm
  obtain ⟨⟨cj, jt'⟩, hcj, he⟩ := htm
  simp only [detTree, Option.map_eq_some_iff] at hD
  obtain ⟨⟨Dc, jd'⟩, hDc, hD'⟩ := hD
  simp only [Prod.mk.injEq] at he hD'
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := hD'
  have hci := hc cj jt' Dc jd' hcj hDc
  have hrsW := pws_refsCut (Cat := Cat) (ws := r.program) hB (p + 1) p (!inv)
    (wrapCuts (oflat Cat r.program p (!inv)).length (dualItemsLen Cat r.program c.items) G) hp
  have hq : (Cat.flatAddr r.program p, !inv).1 < Cat.n1 r.program := flatAddr_lt_n1_of (Cat := Cat) (ws := r.program) hp
  have him : ∀ x, detTreeImg Cat r.program (rleg) i s (.crossing a p inv c) j oT G [] x =
      detCrossImg Cat r.program s (Cat.flatAddr r.program p, !inv)
        (refsCut Cat r.program (p + 1) p (!inv)
          (wrapCuts (oflat Cat r.program p (!inv)).length (dualItemsLen Cat r.program c.items) G)) [] oT (leafCount cj)
        (fun x => (detTreeImg Cat r.program (rleg) i s c j (oT + 16) (innerGaps (oflat Cat r.program p (!inv)).length G)
          [] x).map (dimgPre (p36WrapSteps (refsCut Cat r.program (p + 1) p (!inv)
            (wrapCuts (oflat Cat r.program p (!inv)).length (dualItemsLen Cat r.program c.items) G)).length))) x := by
    intro x
    simp only [detTreeImg, hcj, Option.map_some, Option.getD_some, List.nil_append]
    congr 1
    funext y
    rw [← detTreeImg_pre, List.append_nil]
  cases inv
  · exact Record.detPartEnt_crossing code hX hinP houtP hact hone hσ hdualL hds hσc hW hd hU hUl hext hap hg hq
      hrsW him hci
  · exact Record.detPartEnt_crossing code hX hinP houtP hact hone hσ hdualL hds hσc hW hd hU hUl hext hap hg hq
      hrsW him hci

/-- **The invariant of a listed readout with one more absorbed crossing** (Lemma 14.47): the crossing of the colour leg
by the string `X^∨` of its last crossing is simulated by the wraps by the blocks of `X^∨` round the disc of the readout
with the other crossings, from the invariant of that readout. -/
theorem Record.detSubEnt_readoutSucc (code : RT.Perms ↪ Fin d)
    (hX : X = P.X) (hinP : inProgram = inPC T X (𝐖))
    (houtP : outP = outPC T X (𝐖)) (hact : ∀ t, act t 1 = 1)
    (hone : ∀ a, act 1 a = a) (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hW : Cat.WordsListed r.program)
    (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet (𝐖) (Record.plusD Cat K r) 0 x)
    {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    (hB : Backward r.program) {i : ℕ} {s : Bool} {a k p d j oT : ℕ} {G : List ℕ} {xz : ℕ × ℕ}
    (hx : readoutSplit r.program p = some xz)
    (h : Record.DetSubEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s
      (.readout a k xz.2 d) j (oT + 16) (innerGaps (oflat Cat r.program xz.1 true).length G)) :
    Record.DetSubEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s
      (.readout a k p (d + 1)) j oT G := by
  intro tm jt D jd htm hD
  simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at htm
  obtain ⟨e, he, hee⟩ := htm
  simp only [PlusCatalogue.readoutMap, hx, Option.bind_some, Option.map_eq_some_iff] at he
  obtain ⟨inner, hinner, rfl⟩ := he
  simp only [detTree, Option.map_eq_some_iff] at hD
  obtain ⟨D0, hD0, hDD⟩ := hD
  simp only [detRead, hx, Option.bind_some, Option.map_eq_some_iff] at hD0
  obtain ⟨Dc, hDc, rfl⟩ := hD0
  simp only [Prod.mk.injEq] at hee hDD
  obtain ⟨rfl, rfl⟩ := hee
  obtain ⟨rfl, rfl⟩ := hDD
  have htc : Cat.treeMap r.program (rleg) i s (.readout a k xz.2 d) j = some (inner, j + d + 1) := by
    simp [PlusCatalogue.treeMap, hinner]
  have hci := h inner (j + d + 1) Dc (j + d + 1) htc (by simp [detTree, hDc])
  have hx1 := (readoutSplit_lt hB hx).2.1
  have hrsW := pws_refsCut (Cat := Cat) (ws := r.program) hB (xz.1 + 1) xz.1 true
    (wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length G) hx1
  have hq : (Cat.flatAddr r.program xz.1, true).1 < Cat.n1 r.program :=
    flatAddr_lt_n1_of (Cat := Cat) (ws := r.program) hx1
  have him : ∀ x, detTreeImg Cat r.program (rleg) i s (.readout a k p (d + 1)) j oT G [] x =
      detCrossImg Cat r.program s (Cat.flatAddr r.program xz.1, true)
        (refsCut Cat r.program (xz.1 + 1) xz.1 true
          (wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length G)) [] oT
        (leafCount inner)
        (fun x => (detTreeImg Cat r.program (rleg) i s (.readout a k xz.2 d) j (oT + 16)
          (innerGaps (oflat Cat r.program xz.1 true).length G) [] x).map
            (dimgPre (p36WrapSteps (refsCut Cat r.program (xz.1 + 1) xz.1 true
              (wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length G)).length))) x := by
    intro x
    simp only [detTreeImg, detReadImg, hx, hinner, Option.map_some, Option.getD_some, List.nil_append]
    congr 1
    funext y
    rw [← detReadImg_pre, List.append_nil]
  exact Record.detPartEnt_crossing code hX hinP houtP hact hone hσ hdualL hds hσc hW hd hU hUl hext hap hg hq
    hrsW him hci

end Inv

end SymPlGH.Paper.Section14Record
