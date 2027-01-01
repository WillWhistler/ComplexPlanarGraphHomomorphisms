module

public import SymPlGH.Paper.Section14PlusDetachedCrossInv
public import SymPlGH.Paper.Section14PlusDetachedEqLevel
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetMark

/-! # Every output of a detached subtree has an image in the disc -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

set_option quotPrecheck false
set_option hygiene false

section Cross
variable {ws : WordProgram} {s : Bool} {q : ℕ × Bool} {cj : CExpr P.R.signature} {o : ℕ}

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐘d" => ((q.1, !q.2) : ℕ × Bool)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort ws s false)) (.cup q)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight ws s false [q]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity q) (.tensor cj (.identity 𝐘d))
local notation "𝐭𝐦" => CExpr.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)

/-- Outer outputs are on the strands of the two identities. The remaining
outputs have the image assigned to them by the subtree. -/
private theorem detCrossImg_output {rs : List (ℕ × Bool)} {pre : List Step}
    {inner : ℕ × ℕ → Option DImg} {x : ℕ × ℕ}
    (hrs : blocksW Cat ws rs = portWordAt 𝐖 q)
    (hi : ∀ y ∈ (runTgt 𝐖 cj (o + 16)).map Prod.fst, ∃ dI, inner y = some dI)
    (hx : x ∈ (runTgt 𝐖 𝐭𝐦 o).map Prod.fst) :
    ∃ dI, detCrossImg Cat ws s q rs pre o (leafCount cj) inner x = some dI := by
  by_cases ho : x.1 < o + 16 ∨ x.1 = o + 16 + leafCount cj
  · obtain ⟨a,u,hg,hu⟩ := entDetOuter hx ho
    rw [detCrossImg_of_strand hg]
    exact ⟨_, (crossBlockImg_some s rs pre a (u := u) (by rw [hrs]; exact hu)).2⟩
  have hb := (leafLet_runTgt 𝐖 𝐭𝐦 o x hx).range.2
  rw [leafCount_crossing] at hb
  have h1 : o + 16 ≤ x.1 := by omega
  have h2 : x.1 < o + 16 + leafCount cj := by omega
  rw [detCrossImg_inner_eq h1 h2]
  exact hi x ((entDetInner (s := s) (q := q) (U := fun _ => False) (Or.inr hx) h1 h2).resolve_left id)

end Cross

local notation "𝐖" => Cat.plusProgram r.program
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

variable {i : ℕ} {s : Bool}

private theorem detReadImg_output (hB : Backward r.program) (k : ℕ) :
    ∀ (d p j : ℕ) (tm : CExpr P.R.signature),
      Cat.readoutMap r.program rleg i s k d p j = some tm →
      ∀ (G : List ℕ) (pre : List Step) (o : ℕ) (x : ℕ × ℕ), x ∈ (runTgt 𝐖 tm o).map Prod.fst →
        ∃ dI, detReadImg Cat r.program rleg i s k d p j o G pre x = some dI
  | 0, p, j, tm, htm, G, pre, o, x, hx => by
      have hb := (leafLet_runTgt 𝐖 tm o x hx).range
      simp [detReadImg, htm, hb.1, hb.2]
  | d + 1, p, j, tm, htm, G, pre, o, x, hx => by
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at htm
      obtain ⟨xz,hz,inner,hin,rfl⟩ := htm
      have hrs := pws_refsCut (Cat := Cat) hB (xz.1 + 1) xz.1 true
        (wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length G)
        (readoutSplit_lt hB hz).2.1
      simp only [detReadImg, hz, hin, Option.map_some, Option.getD_some]
      exact detCrossImg_output (q := (Cat.flatAddr r.program xz.1, true)) hrs
        (detReadImg_output hB k d xz.2 j inner hin _ _ _) hx

mutual
private theorem detTreeImg_output (hB : Backward r.program) :
    ∀ (t : RTree) (j : ℕ) (tm : CExpr P.R.signature) (jt : ℕ), t.NodesBelow r.program.length →
      Cat.treeMap r.program rleg i s t j = some (tm, jt) →
      ∀ (G : List ℕ) (pre : List Step) (o : ℕ) (x : ℕ × ℕ), x ∈ (runTgt 𝐖 tm o).map Prod.fst →
        ∃ dI, detTreeImg Cat r.program rleg i s t j o G pre x = some dI
  | .corner _, _, _, _, _, htm, _, _, _, _, _ => by simp [PlusCatalogue.treeMap] at htm
  | .readout _ k p d, j, tm, jt, _, htm, G, pre, o, x, hx => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at htm
      obtain ⟨e, he, h⟩ := htm
      cases h
      rw [detTreeImg]
      exact detReadImg_output hB k d p j _ he G pre o x hx
  | .equality cs, j, tm, jt, hn, htm, G, pre, o, x, hx => by
      rw [detTreeImg]
      exact detForestImg_output hB cs j tm jt hn (by simpa [PlusCatalogue.treeMap] using htm) G pre o x hx
  | .crossing _ p inv c, j, tm, jt, hn, htm, G, pre, o, x, hx => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at htm
      obtain ⟨⟨cj, jt'⟩, hcj, he⟩ := htm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      have hrs := pws_refsCut (Cat := Cat) hB (p + 1) p (!inv)
        (wrapCuts (oflat Cat r.program p (!inv)).length (dualItemsLen Cat r.program c.items) G) hn.1
      simp only [detTreeImg, hcj, Option.map_some, Option.getD_some]
      cases inv <;> exact detCrossImg_output hrs
        (detTreeImg_output hB c j cj jt' hn.2 hcj _ _ _) hx

private theorem detForestImg_output (hB : Backward r.program) :
    ∀ (cs : RForest) (j : ℕ) (tm : CExpr P.R.signature) (jt : ℕ), cs.NodesBelow r.program.length →
      Cat.forestMap r.program rleg i s cs j = some (tm, jt) →
      ∀ (G : List ℕ) (pre : List Step) (o : ℕ) (x : ℕ × ℕ), x ∈ (runTgt 𝐖 tm o).map Prod.fst →
        ∃ dI, detForestImg Cat r.program rleg i s cs j o G pre x = some dI
  | .nil, _, _, _, _, htm, _, _, _, _, _ => by simp [PlusCatalogue.forestMap] at htm
  | .cons t .nil, j, tm, jt, hn, htm, G, pre, o, x, hx => by
      rw [detForestImg]
      exact detTreeImg_output hB t j tm jt hn.1 (by simpa [PlusCatalogue.forestMap] using htm) G pre o x hx
  | .cons t (.cons t' rest), j, tm, jt, hn, htm, G, pre, o, x, hx => by
      simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at htm
      obtain ⟨dup,hdup,⟨tmt,jtt⟩,htj,⟨rm,jr⟩,hrj,hE⟩ := htm
      simp only [Prod.mk.injEq] at hE
      obtain ⟨rfl,rfl⟩ := hE
      have hlc := leafCount_eqDup hdup
      simp only [runTgt, hlc, List.map_append, List.mem_append] at hx
      rw [detForestImg.eq_3 _ _ _ _ _ _ _ _ _ _ _ _ (by simp)]
      simp only [htj, hrj, Option.map_some, Option.getD_some]
      rcases hx with hx | hx
      · have hr := (leafLet_runTgt 𝐖 rm _ x hx).range
        rw [ite_eq_right (by omega), ite_eq_left hr]
        exact detForestImg_output hB (.cons t' rest) jtt rm jr hn.2 hrj _ _ _ x hx
      · have ht := (leafLet_runTgt 𝐖 tmt _ x hx).range
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact detTreeImg_output hB t (j+1) tmt jtt hn.1 htj _ _ _ x hx
end

/-- The target clause of the detached node facts. It depends only on the
successful expansion and the node bounds, independently of the disc legs. -/
theorem detTreeImg_total (hB : Backward r.program) {t : RTree} (hNB : t.NodesBelow r.program.length)
    {j jt : ℕ} {tm : CExpr P.R.signature} (htm : Cat.treeMap r.program rleg i s t j = some (tm,jt))
    (G : List ℕ) (o k : ℕ) (a : (ℕ × ℕ) × Bool) (ha : (runTgt 𝐖 tm o)[k]? = some a) :
    ∃ dI, detTreeImg Cat r.program rleg i s t j o G [] a.1 = some dI :=
  detTreeImg_output hB t j tm jt hNB htm G [] o a.1 (List.mem_map.mpr ⟨a,List.mem_of_getElem? ha,rfl⟩)


end SymPlGH.Paper.Section14Record
