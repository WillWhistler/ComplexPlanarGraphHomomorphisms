module

public import SymPlGH.Paper.Section14PlusXcnDetBase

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


local notation "𝐁" => blocksW Cat r.program
local notation "𝐘" rs:arg j:arg => Cat.pws r.program [blockPort Cat r.program (List.getD rs j (0,false))]

/-- Split a letter in a block back to the index of that block and the local index. -/
theorem detCup_block : ∀ (rs : List (ℕ × Bool)) (k j : ℕ), k < rs.length → j < (𝐘 rs k).length →
    (𝐁 (rs.take k)).length + j < (𝐁 rs).length ∧
    (𝐁 rs)[(𝐁 (rs.take k)).length + j]? = (𝐘 rs k)[j]? ∧
    lensSplit (blockLens Cat r.program rs) ((𝐁 (rs.take k)).length + j) = (k, j)
  | [], _, _, hk, _ => by simp at hk
  | q :: rs, 0, j, _, hj => by
    simp only [List.getD_cons_zero] at hj
    simp only [List.take_zero, List.getD_cons_zero, show 𝐁 [] = [] from rfl, List.length_nil, Nat.zero_add,
      blocksW_cons, List.length_append, List.getElem?_append_left hj, blockLens_cons, lensSplit, ite_eq_left hj, and_true]
    omega
  | q :: rs, k+1, j, hk, hj => by
    simp only [List.getD_cons_succ] at hj
    obtain ⟨h₁,h₂,h₃⟩ := detCup_block rs k j (by simpa using hk) hj
    simp only [List.take_succ_cons, List.getD_cons_succ, blocksW_cons, List.length_append,
      Nat.add_assoc, blockLens_cons, lensSplit]
    rw [ite_eq_right (by omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h₂, h₃]
    exact ⟨by omega, rfl, rfl⟩

/-- Lift an exact detached image through a constructor at a fixed path. -/
theorem Record.DetPartCup.under {tm tc : CExpr P.R.signature} {o b : ℕ} {D Dc : Disc Letter 𝐀}
    {im ic : List Step → ℕ × ℕ → Option DImg} {es : List GeomEntry}
    (h : Record.DetPartCup Cat K r tc Dc b ic es) (p : List Step)
    (hl : ∀ z ∈ leavesFrom tc b, z ∈ leavesFrom tm o)
    (hs : ∀ q, (D.term 𝐊).sub (p ++ q) = (Dc.term 𝐊).sub q)
    (hi : ∀ (pre : List Step) (x : ℕ × ℕ), b ≤ x.1 → x.1 < b + leafCount tc →
      im pre x = ic (pre ++ p) x) :
    Record.DetPartCup Cat K r tm D o im (prefE p es) := by
  intro u hu
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
  obtain ⟨q, hq, hn, ha, hj⟩ := h e he
  obtain ⟨h₁,h₂⟩ := leavesFrom_idx_bound _ _ _ hq
  change Record.DetCupImg Cat K r tm o D im (p ++ e.1, e.2)
  refine ⟨q, hl _ hq, hn, ?_, fun j hj' => ⟨(hj j hj').1, fun pre => ?_⟩⟩
  · simpa only [List.append_assoc, hs] using ha
  · let x := bandKeyStart Cat K r e.2.2
    exact (hi pre (x.1, x.2 + j) h₁ h₂).trans (by simpa only [List.append_assoc] using (hj j hj').2 (pre ++ p))


end SymPlGH.Paper.Section14Record
