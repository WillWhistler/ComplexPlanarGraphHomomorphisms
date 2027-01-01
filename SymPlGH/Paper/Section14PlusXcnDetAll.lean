module

public import SymPlGH.Paper.Section14PlusXcnDetStep

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐀" => Section14Composite.Piece P
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)


variable (hB : Backward r.program) (wl : ℕ → Word)
  (hf : Cat.flat r.program = flatD wl r.program) (ha : Cat.flatAddr r.program = flatAddrD wl r.program)

include hB hf ha

variable (i : ℕ) (s : Bool)


/-- The cup images along the successive crossings absorbed at a listed readout. -/
theorem Record.detReadCup_all (k : ℕ) : ∀ (d p j o : ℕ) (G : List ℕ)
    (tm : CExpr P.R.signature) (D : Disc Letter 𝐀),
    Cat.readoutMap r.program rleg i s k d p j = some tm →
    detRead Cat r.program leg i s k d p j G = some D →
    Record.DetPartCup Cat K r tm D o (detReadImg Cat r.program rleg i s k d p j o G)
      (Record.detReadE Cat K r k d p o G)
  | 0, p, j, o, G, tm, D, ht, hd => by
    simp only [detRead, Option.map_eq_some_iff] at hd
    obtain ⟨e, -, rfl⟩ := hd
    rw [Record.detReadE]
    exact fun _ h => by cases h
  | d + 1, p, j, o, G, tm, D, ht, hd => by
    cases hx : readoutSplit r.program p with
    | none => simp [PlusCatalogue.readoutMap, hx] at ht
    | some xz =>
      simp only [PlusCatalogue.readoutMap, hx, Option.bind_some, Option.map_eq_some_iff] at ht
      obtain ⟨cj, hc, rfl⟩ := ht
      simp only [detRead, hx, Option.bind_some, Option.map_eq_some_iff] at hd
      obtain ⟨Dc, hDc, rfl⟩ := hd
      rw [Record.detReadE, hx]
      have h := Record.detReadCup_all k d xz.2 j (o + 16) _ cj Dc hc hDc
      simpa only [Record.DetPartCup, Record.DetCupImg, detReadImg, hx, hc,
        Option.map_some, Option.getD_some] using!
        Record.detPartCup_crossing Cat K r hB wl hf ha s true
          (wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length G)
          (readoutSplit_lt hB hx).2.1 h

-- The forest uses these hypotheses through its recursive calls on trees.
set_option linter.unusedSectionVars false in
set_option maxHeartbeats 3200000 in
mutual
/-- Every crossing entry in a detached tree reads its letters from the original cup. -/
theorem Record.detTreeCup_all : ∀ (t : RTree), t.NodesBelow r.program.length → ∀ (j o : ℕ) (G : List ℕ),
    Record.DetTreeCup Cat K r leg i s t j o G
  | .equality cs, h, j, o, G => by
    intro tm jt D jd ht hd
    simp only [PlusCatalogue.treeMap] at ht
    simp only [detTree] at hd
    rw [Record.detTreeE]
    simpa only [Record.DetPartCup, Record.DetCupImg, detTreeImg] using
      Record.detForestCup_all cs h j o G tm jt D jd ht hd
  | .crossing a p inv c, h, j, o, G => by
    intro tm jt D jd ht hd
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at ht
    obtain ⟨⟨cj, jt'⟩, hc, he⟩ := ht
    simp only [detTree, Option.map_eq_some_iff] at hd
    obtain ⟨⟨Dc, jd'⟩, hDc, he'⟩ := hd
    simp only [Prod.mk.injEq] at he he'
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl⟩ := he'
    rw [Record.detTreeE]
    have hsub := Record.detTreeCup_all c h.2 j (o + 16) _ cj jt' Dc jd' hc hDc
    have he' := Record.detPartCup_crossing Cat K r hB wl hf ha s (!inv)
      (wrapCuts (oflat Cat r.program p (!inv)).length (dualItemsLen Cat r.program c.items) G) h.1 hsub
    cases inv <;> simpa only [Record.DetPartCup, Record.DetCupImg, detTreeImg, hc, Option.map_some,
      Option.getD_some] using! he'
  | .readout a k p d, _, j, o, G => by
    intro tm jt D jd ht hd
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at ht
    obtain ⟨_, htm, rfl, -⟩ := ht
    simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hd
    obtain ⟨_, hD, rfl, -⟩ := hd
    rw [Record.detTreeE]
    simpa only [Record.DetPartCup, Record.DetCupImg, detTreeImg] using
      Record.detReadCup_all Cat K r leg hB wl hf ha i s k d p j o G _ _ htm hD
  | .corner a, _, _, _, _ => by
    intro tm jt D jd ht
    simp [PlusCatalogue.treeMap] at ht

/-- All further subtrees of a detached equality tensor satisfy the same invariant. -/
theorem Record.detForestCup_all : ∀ (cs : RForest), cs.NodesBelow r.program.length → ∀ (j o : ℕ) (G : List ℕ),
    Record.DetForestCup Cat K r leg i s cs j o G
  | .nil, _, _, _, _ => by
    intro tm jt D jd ht
    simp [PlusCatalogue.forestMap] at ht
  | .cons t .nil, h, j, o, G => by
    intro tm jt D jd ht hd
    simp only [PlusCatalogue.forestMap] at ht
    simp only [detForest] at hd
    rw [Record.detForestE]
    simpa only [Record.DetPartCup, Record.DetCupImg, detForestImg] using
      Record.detTreeCup_all t h.1 j o G tm jt D jd ht hd
  | .cons t (.cons t' ts), h, j, o, G => by
    intro tm jt D jd ht hd
    simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨dup, hdup, ⟨b, jb⟩, hb, ⟨a, ja⟩, ha', he⟩ := ht
    simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
    obtain ⟨dupD, -, ⟨Dt, jdt⟩, hdt, ⟨Dr, jdr⟩, hdr, he'⟩ := hd
    simp only [Prod.mk.injEq] at ha' hdr he he'
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨rfl,rfl⟩ := he'
    have hcnt := treeMap_detTree_snd Cat r.program rleg leg i s t (j + 1) _ hb hdt
    subst jdt
    rw [Record.detForestE]
    case x_4 => simp
    simp only [hb, ha', Option.map_some, Option.getD_some]
    have hdup' := leafCount_eqDup hdup
    have hR := Record.detForestCup_all (.cons t' ts) h.2 jb (o + 6) G _ _ _ _ ha' hdr
    have hT := Record.detTreeCup_all t h.1 (j + 1) (o + 6 + leafCount a) _ _ _ _ _ hb hdt
    intro e he
    rcases List.mem_append.mp he with he | he
    · refine Record.DetPartCup.under Cat K r hR [Step.compR, Step.tens_l] ?_
        (eqDisc_sub_r s dupD Dr Dt) ?_ e he
      · intro z hz
        simp only [leavesFrom, List.mem_append, hdup']
        exact Or.inr (Or.inl hz)
      · intro pre x hx1 hx2
        rw [detForestImg.eq_3 _ _ _ _ _ _ _ _ _ _ _ _ (by simp)]
        simp only [hb, ha', Option.map_some, Option.getD_some]
        rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_left_iff.mpr (fun h => absurd ⟨hx1, hx2⟩ h)]
    · refine Record.DetPartCup.under Cat K r hT [Step.compR, Step.tens_r, Step.tens_l] ?_
        (eqDisc_sub_t s dupD Dr Dt) ?_ e he
      · intro z hz
        simp only [leavesFrom, List.mem_append, hdup']
        exact Or.inr (Or.inr hz)
      · intro pre x hx1 hx2
        rw [detForestImg.eq_3 _ _ _ _ _ _ _ _ _ _ _ _ (by simp)]
        simp only [hb, ha', Option.map_some, Option.getD_some]
        rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_right_iff.mpr (fun h => by omega)]
end


end SymPlGH.Paper.Section14Record
