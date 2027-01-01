module

public import SymPlGH.Paper.Section14PlusDetachedNodeShapes
public import SymPlGH.Paper.Section14PlusDiscEntStepsLight
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetFront
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetOut
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetTwo
public import SymPlGH.Paper.Section14PlusDiscEntLoc

/-! # The typed entries of the last tensors and crossing at a detached node -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (U : ℕ × ℕ → Prop) (yT yD : List (Fin d))
  (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐱" => Record.xAt Cat K r
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
variable {Cat K r leg cands ext T code act U yT yD Δr} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1

local notation "𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr

set_option maxHeartbeats 1200000 in
theorem Record.entSim_detached_top {s : Bool} {Y : List (ℕ × Bool)} {incl one tm two : CExpr P.R.signature}
    {i jt o iT vbT oD iD vbD : ℕ} {l : H}
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (h2 : Cat.occAt r.program (rleg) i jt (Cat.eqTwo s)
      [Cat.colourLetter s true, Cat.colourLetter s false] [] = some two)
    (hT : PosAtL 𝐎 1 (Record.plusD Cat K r) (detachedE Cat r.program s Y incl one tm two) o iT vbT l)
    (hG : PosAtL 𝐎 1 𝐜𝐃 (detTopE Cat r.program s incl one two) oD iD vbD l)
    (hoB : 𝐎 (.identity (Cat.colourPort r.program s false)) = 1)
    (hnoA : ¬ U (o + leafCount incl, 0))
    (hnoB : ¬ U (o + leafCount incl + 1 + leafCount one + leafCount tm, 0))
    (hnoA2 : ¬ U (o + leafCount incl + 1 + leafCount one + leafCount tm + 1, 0))
    (hlmC : ∀ x : ℕ × ℕ, U x → o ≤ x.1 → x.1 < o + leafCount incl + 1 + leafCount one →
      𝐌 x = (oD + (x.1 - o), x.2))
    (hJ : 𝐒 tm (o + leafCount incl + 1 + leafCount one) l)
    (hC : 𝐒 (Cat.crossLeft r.program s false Y) (o + leafCount incl + 1 + leafCount one + leafCount tm + 2) l)
    (hY : 𝐒 (Cat.idPorts r.program Y) (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
      leafCount (Cat.crossLeft r.program s false Y) + leafCount two) l) :
    𝐒 (detachedE Cat r.program s Y incl one tm two) o l := by
  unfold detachedE at hT ⊢
  unfold detTopE at hG
  have hOne := hG.compR.compL.tens_r.tens_l
  have e : permLift (1 : H) l = l := by simp [permLift]
  rw [hoB, e] at hOne
  refine Record.entSim_comp (Record.entSim_loc hG.compL (fun x hu hlo hhi => hlmC x hu hlo (by omega))) ?_
  refine Record.entSim_comp (Record.entSim_tensor (entDetNoId (s := s) (b := true) hnoA) ?_) ?_
  · refine Record.entSim_tensor ?_ ?_
    · rw [hoB, e]
      refine Record.entSim_comp (Record.entSim_loc hOne ?_) hJ
      intro x hu h1 h2
      simp only [leafCount] at h1 h2 ⊢
      rw [hlmC x hu (by omega) h2]
      exact Prod.ext (by simp only; omega) rfl
    · simp only [leafCount, ← Nat.add_assoc]
      exact entDetNoId (s := s) (b := false) hnoB
  · refine Record.entSim_comp (Record.entSim_tensor ?_ ?_) (Record.entSim_tensor ?_ ?_)
    · simp only [leafCount, ← Nat.add_assoc]
      exact entDetNoId (s := s) (b := true) hnoA2
    · simpa only [leafCount, ← Nat.add_assoc] using hC
    · exact Record.entSim_detTwo hU h2 hT.compR.compR.compR.tens_l.posAt
    · simpa only [leafCount, ← Nat.add_assoc] using hY

end SymPlGH.Paper.Section14Record
