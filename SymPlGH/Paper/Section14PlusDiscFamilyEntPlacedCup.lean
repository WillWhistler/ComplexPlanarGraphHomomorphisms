module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCupGroups
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCupSuffix
public import SymPlGH.Paper.Section14PlusDiscFamilyEntInsBlocks
public import SymPlGH.Paper.Section14PlusDiscNodeTyping
public import SymPlGH.Paper.Section14PlusDiscRotateSim

/-! # Typed readings of a cup written as a sequence of nested blocks -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop} {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr
local notation "𝐄𝐈" => Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr


variable (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
  (hdualL : ∀ (m : H) (y : Letter),
    T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
include hσ hdualL hds


/-- The new cup of a placement read in the disc of the root. -/
theorem Record.entSim_placeCup_new (code : RT.Perms ↪ Fin d)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (HD : ValueHyps Cat dimE K wk m₀ leg r)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n)) (hw : WrapNodeAt Cat K r i o)
    {c : List Item × List Item} (hc : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    {iD vbD : ℕ} {lD : H}
    (hD : PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD) :
    𝐄𝐒 (.cup (Cat.flatAddr r.program p, false))
      (o + leafCount (Record.xAt Cat K r a) + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)))
      (permLift (𝐎 (Cat.idPorts r.program (Cat.ports r.program c.2))) lD) := by
  obtain ⟨-, c', hc', hx⟩ := Record.xAt_placeCup hw he
  rw [hc] at hc'; cases hc'
  -- the disc of the node
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  rw [hP] at hΔi
  simp only [nodeParts, hc] at hΔi
  rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
    simp only [hA, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hΔi
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hA
  subst hΔi
  obtain ⟨hva, hpa, hna, hX⟩ := Record.placeCup_allowed HD hnc hS i p a n he c da hc hda'
  set Xs := cupBlocks Cat r.program p (Record.gapPlan Cat K r) with hXs
  set nD := (discLetters Cat r.program c.1).length with hnD
  have hsub : ∀ e ∈ insCupsEL (𝐊) isDiscL splitAtL cutAtL da nD Xs
      (fun j => ([], Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o,
        .cup (Xs.getD j []).length (((Xs.take j).map List.length).sum)))
      (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1,
      e ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := fun e he => by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp only [he', ha, dite_true, hc, hA, List.mem_cons]
    exact Or.inr (Or.inr he)
  have hd := ((Record.partsAt'_letters HD hnc hrot hS (ha.trans hi)).1 da hda').2.1
  obtain ⟨hfs, hfl⟩ := Record.placeCup_front_split HD hnc hS he hc hda'
  have hoC : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o =
      o + leafCount (Record.xAt Cat K r a) + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)) := by
    simp [Record.childOff, hx, compressedBase]
  refine Record.entSim_cupBlocks hσ hdualL hds hfl hext hap hF hroot hD ?_
  intro j hj
  obtain ⟨hL, e', he0, hk', ha', hl'⟩ :=
    Record.placedCups_lift HD.pieces code hact hone hσ hva hd hpa hna hX
      (fun j => ⟨rfl, rfl, fun m => rfl⟩) hsub hh (hF.partsDen hdR) j hj
  rw [hoC] at hk'
  refine ⟨hL, e', he0, hk', ha', ?_⟩
  rw [hl' lD, hfs, hnD, List.drop_left, outPC_idPorts]
  rfl

end SymPlGH.Paper.Section14Record
