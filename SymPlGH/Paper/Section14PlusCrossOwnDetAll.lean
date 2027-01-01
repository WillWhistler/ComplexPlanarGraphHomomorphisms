module

public import SymPlGH.Paper.Section14PlusCrossOwnDetStep
public import SymPlGH.Paper.Section14PlusCrossOwnDetEq
public import SymPlGH.Paper.Section14PlusDetachedEqImg
public import SymPlGH.Paper.Section14RecordPlusValueTrees

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed r.program) (hB : Backward r.program) (wl : ℕ → Word)
  (hf : Cat.flat r.program = flatD wl r.program) (ha : Cat.flatAddr r.program = flatAddrD wl r.program)

variable (i : ℕ) (s : Bool)
include hσ hW hB hf ha

/-- The lifts along the successive crossings absorbed at a listed readout. -/
theorem Record.detReadLift_all (k : ℕ) : ∀ (d p j o : ℕ) (G : List ℕ)
    (tm : CExpr P.R.signature) (D : Disc Letter 𝐀),
    Cat.readoutMap r.program rleg i s k d p j = some tm →
    detRead Cat r.program leg i s k d p j G = some D →
    Record.DetPartLift Cat K r T tm D o (Record.detReadE Cat K r k d p o G)
  | 0, p, j, o, G, tm, D, ht, hd => by
    simp only [detRead, Option.map_eq_some_iff] at hd
    obtain ⟨e, -, rfl⟩ := hd
    rw [Record.detReadE]
    exact Record.detPartLift_readout Cat K r T i s k p j o ht
  | d + 1, p, j, o, G, tm, D, ht, hd => by
    cases hx : readoutSplit r.program p with
    | none => simp [PlusCatalogue.readoutMap, hx] at ht
    | some xz =>
      simp only [PlusCatalogue.readoutMap, hx, Option.bind_some, Option.map_eq_some_iff] at ht
      obtain ⟨cj, hc, rfl⟩ := ht
      simp only [detRead, hx, Option.bind_some, Option.map_eq_some_iff] at hd
      obtain ⟨Dc, hDc, rfl⟩ := hd
      rw [Record.detReadE, hx]
      have h := Record.detReadLift_all k d xz.2 j (o + 16) _ cj Dc hc hDc
      exact Record.detPartLift_crossing Cat K r T hσ hW hB wl hf ha s true _ (readoutSplit_lt hB hx).2.1 h

-- The forest uses these hypotheses through its recursive calls on trees.
set_option linter.unusedSectionVars false in
set_option maxHeartbeats 1600000 in
mutual
/-- Every crossing entry in a detached tree reads its station from the original cup. -/
theorem Record.detTreeLift_all : ∀ (t : RTree), t.NodesBelow r.program.length → ∀ (j o : ℕ) (G : List ℕ),
    Record.DetTreeLift Cat K r leg T i s t j o G
  | .equality cs, h, j, o, G => by
    intro tm jt D jd ht hd
    simp only [PlusCatalogue.treeMap] at ht
    simp only [detTree] at hd
    rw [Record.detTreeE]
    exact Record.detForestLift_all cs h j o G tm jt D jd ht hd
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
    have hsub := Record.detTreeLift_all c h.2 j (o + 16) _ cj jt' Dc jd' hc hDc
    cases inv <;> exact Record.detPartLift_crossing Cat K r T hσ hW hB wl hf ha s _ _ h.1 hsub
  | .readout a k p d, _, j, o, G => by
    intro tm jt D jd ht hd
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at ht
    obtain ⟨_, htm, rfl, -⟩ := ht
    simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hd
    obtain ⟨_, hD, rfl, -⟩ := hd
    rw [Record.detTreeE]
    exact Record.detReadLift_all Cat K r leg T hσ hW hB wl hf ha i s k d p j o G _ _ htm hD
  | .corner a, _, _, _, _ => by
    intro tm jt D jd ht
    simp [PlusCatalogue.treeMap] at ht

/-- All further subtrees of a detached equality tensor satisfy the same invariant. -/
theorem Record.detForestLift_all : ∀ (cs : RForest), cs.NodesBelow r.program.length → ∀ (j o : ℕ) (G : List ℕ),
    Record.DetForestLift Cat K r leg T i s cs j o G
  | .nil, _, _, _, _ => by
    intro tm jt D jd ht
    simp [PlusCatalogue.forestMap] at ht
  | .cons t .nil, h, j, o, G => by
    intro tm jt D jd ht hd
    simp only [PlusCatalogue.forestMap] at ht
    simp only [detForest] at hd
    rw [Record.detForestE]
    exact Record.detTreeLift_all t h.1 j o G tm jt D jd ht hd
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
    exact Record.detPartLift_eq Cat K r T s (leafCount_eqDup hdup)
      (Record.detForestLift_all (.cons t' ts) h.2 jb (o + 6) G _ _ _ _ ha' hdr)
      (Record.detTreeLift_all t h.1 (j + 1) (o + 6 + leafCount a) _ _ _ _ _ hb hdt)
end


end SymPlGH.Paper.Section14Record
