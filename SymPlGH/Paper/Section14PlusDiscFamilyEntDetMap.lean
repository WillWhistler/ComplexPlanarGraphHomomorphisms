module

public import SymPlGH.Paper.Section14PlusDetachedCrossLetters
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetMark
public import SymPlGH.Paper.Section14PlusDiscNodeStepApply
public import SymPlGH.Paper.Section14PlusDiscRotateLifts

/-! # Typed crossing entries off the subtree. Both marked letters and output letters reach the corresponding cup or left identity. -/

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

variable {Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr}

set_option maxHeartbeats 2000000 in
theorem Record.entDetMap
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet (𝐖) (Record.plusD Cat K r) 0 x)
    {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    {rs : List (ℕ × Bool)} {Dc : Disc Letter (Section14Composite.Piece P)} {oT : ℕ}
    {im imc : ℕ × ℕ → Option DImg} (hq : q.1 < Cat.n1 r.program)
    (hrsW : blocksW Cat r.program rs = portWordAt (𝐖) q)
    (him : ∀ x, im x = detCrossImg Cat r.program s q rs [] oT (leafCount cj)
      (fun x => (imc x).map (dimgPre (p36WrapSteps rs.length))) x)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    {Ws : List (List Step)} {Fc : Disc Letter (Section14Composite.Piece P)} {Ec' : List LetterEntry} {σc : ℕ → ℕ}
    {iT vbT : ℕ} (hT : PosAt (Record.plusD Cat K r) 𝐭𝐦 oT iT vbT)
    (hl : Record.DetSubLink Cat K r leg cands ext Δr (crossWraps Cat r.program s rs Dc)
      (detSubEntries Cat r 𝐭𝐦 (crossWraps Cat r.program s rs Dc) oT im) Pth F σ E')
    (h : DetWrapsB Cat r.program s Dc rs (detSubEntries Cat r 𝐭𝐦 (crossWraps Cat r.program s rs Dc) oT im) F E' σ Ws Fc Ec' σc)
    (x : ℕ × ℕ) (hux : detEntU 𝐖 U 𝐭𝐦 oT x) (hLL : LeafLet 𝐖 𝐭𝐦 oT x)
    (hx1 : oT ≤ x.1) (hx2 : x.1 < oT + 16 ∨ x.1 = oT + 16 + leafCount cj) :
    ∃ a u, detCrossStrand (portWordAt 𝐖 q).length oT (leafCount cj) x = some (a,u) ∧ u < (portWordAt 𝐖 q).length ∧
      𝐌 x = if a then crossLeftP Cat r.program s rs Ws (𝐅 F) (compressedBase 𝐜𝐃 Pth 0) u
        else crossCupP Cat r.program rs Ws (𝐅 F) (compressedBase 𝐜𝐃 Pth 0) u := by
  have hsubF := compressedSub_flatten (Cat := Cat) (ws := r.program) (FamDiscAt.sub (K := 𝐊) hl.1)
  have hNn : (blocksW Cat r.program rs).length = (portWordAt (𝐖) q).length := by rw [hrsW]
  obtain ⟨x1, x2⟩ := x
  simp only at hx1 hx2
  have hr : x1 < oT + leafCount 𝐭𝐦 := hLL.range.2
  have hs : ∃ a u, detCrossStrand (portWordAt 𝐖 q).length oT (leafCount cj) (x1,x2) = some (a,u) ∧ u < (portWordAt 𝐖 q).length := by
    rcases hux with hux | hout
    · obtain ⟨e, he, he1, hePD, hxe⟩ := leafLet_sub_pos hT (hUl _ hux) hx1 hr
      rcases crossing_letter_cases hq (Cat.colourLetter_mem s false) he he1 hxe (by simp only; omega) with
        ⟨a, u, hstr, hu⟩ | hcolr
      · exact ⟨a, u, hstr, hu⟩
      · exfalso
        have hc := colAt_of_leaf (Cat := Cat) (r := r) (leavesFrom_nodup _ 0)
          (show (x1, e.2) ∈ leavesFrom (Record.plusD Cat K r) 0 by
            have he1' : e.1 = x1 := he1
            rw [← he1']; exact hePD) x2
        rw [hU _ hux, hcolr] at hc
        simp at hc
    · exact entDetOuter hout hx2
  obtain ⟨a, u, hstr, hu⟩ := hs
  refine ⟨a, u, hstr, hu, ?_⟩
  have hu' : u < (blocksW Cat r.program rs).length := by rw [hNn]; exact hu
  obtain ⟨hb, hbi⟩ := crossBlockImg_some (Cat := Cat) (ws := r.program) s rs [] a hu'
  have himx := him (x1, x2)
  rw [detCrossImg_of_strand hstr, hbi, List.nil_append] at himx
  have hat := crossWraps_sub_cup Cat r.program s Dc rs _ hb
  have hmem := idxEntries_mem (o := oT) (nLeaves := leafCount 𝐭𝐦) (bound := letterBound (𝐖) 𝐭𝐦)
    (idx := fun x => ((im x).filter fun dI => isAtomB (((crossWraps Cat r.program s rs Dc).term 𝐊).sub dI.1)).map
      fun _ => Nat.pair x.1 x.2)
    (tgt := fun j => ((im (Nat.unpair j)).filter fun dI =>
      isAtomB (((crossWraps Cat r.program s rs Dc).term 𝐊).sub dI.1)).getD ([], 0, 0))
    (x := (x1, x2)) (j := Nat.pair x1 x2) (by simp [himx, Option.filter, hat]) hx1 hr (LeafLet.bound _ hLL)
  have ht : ((im (Nat.unpair (Nat.pair x1 x2))).filter fun dI =>
      isAtomB (((crossWraps Cat r.program s rs Dc).term 𝐊).sub dI.1)).getD ([], 0, 0) =
      (p36WrapSteps (lensSplit (blockLens Cat r.program rs) u).1 ++ [Step.compL, Step.tens_r],
        (if a then wrapLeftOff Cat r.program s (rs.getD (lensSplit (blockLens Cat r.program rs) u).1 (0, false)) +
          (lensSplit (blockLens Cat r.program rs) u).2 else 2 * (lensSplit (blockLens Cat r.program rs) u).2), 0) := by
    rw [Nat.unpair_pair, himx]; simp [Option.filter, hat]
  simp only [ht] at hmem
  have hin := mem_innerEs (lensSplit (blockLens Cat r.program rs) u).1 (rest := [Step.compL, Step.tens_r]) hmem rfl
    (by simp [partL])
  obtain ⟨e1, he1m, f1, f2, f3⟩ := DetWrapsB.edge h _ hb _ (underE_of_mem hin) (Or.inl (by simp))
  obtain ⟨e0, he0, m1, m2, m3⟩ := hl.2.2 e1 he1m
  have hy : letterAtEntry (𝐖) 𝐜𝐃 extMap e0 (x1, x2) =
      some (compressedBase (𝐅 F) (levelPath Ws (lensSplit (blockLens Cat r.program rs) u).1)
        (compressedBase 𝐜𝐃 Pth 0) + 3 +
        (if a then wrapLeftOff Cat r.program s (rs.getD (lensSplit (blockLens Cat r.program rs) u).1 (0, false)) +
          (lensSplit (blockLens Cat r.program rs) u).2 else 2 * (lensSplit (blockLens Cat r.program rs) u).2), 0) := by
    unfold letterAtEntry
    rw [m3, f3]
    simp only [partL]
    rw [m1, f1]
    simp only [List.nil_append]
    rw [compressedBase_append_of _ _ _ _ _ hsubF, DetWrapsB.cupBase h hb]
    exact hg _ _ _ _ _
  rw [letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext 𝐜𝐃 hap he0 hy]
  cases a <;> simp [crossCupP, crossLeftP, Nat.add_assoc]

end Inv
end SymPlGH.Paper.Section14Record
