module

public import SymPlGH.Paper.Section14PlusDiscFamilyROff
public import SymPlGH.Paper.Section14PlusDiscFamilyExtractProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-! The fold computing right offsets. Count the group elements on the stack, including the
front of each frame, before applying the uniform bound for a finite type. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)

private def rOffCount {H : Type} (s : ROffState H) : ℕ :=
  (s.map fun f => f.2.length + 1).sum

private theorem rOffCount_cons {H : Type} (f : ROffFrame H) (s : ROffState H) :
    rOffCount (f :: s) = f.2.length + 1 + rOffCount s := by
  simp only [rOffCount, List.map_cons, List.sum_cons]

private theorem rOffHead_count {H : Type} [Group H] (s : ROffState H) :
    (s.headD (1, [])).2.length + rOffCount s.tail ≤ rOffCount s := by
  cases s with
  | nil => exact le_rfl
  | cons f s =>
    rw [rOffCount_cons, List.headD_cons, List.tail_cons]
    omega

private theorem rOffStep_count {H : Type} [Group H] (s : ROffState H) (t : ROffTok H) :
    rOffCount (rOffStep s t) ≤ rOffCount s + 2 := by
  have hf := rOffHead_count s
  have hg := rOffHead_count s.tail
  simp only [rOffStep]
  split_ifs <;>
    (try simp only [rOffCount_cons, List.length_cons, List.length_nil, List.length_map,
      List.length_append, List.length_tail]) <;> omega

private theorem rOffFold_count {H : Type} [Group H] (l : List (ROffTok H)) (s : ROffState H) :
    rOffCount (l.foldl rOffStep s) ≤ rOffCount s + 2 * l.length := by
  induction l generalizing s with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons, List.length_cons]
    have := rOffStep_count s t
    specialize ih (rOffStep s t)
    omega

def rOffUnitSize (H : Type) [Fintype H] : ℕ :=
  4 * finBitEncodingUniformBound (Fintype.card H) + 8

private theorem rOffState_size {H : Type} [Fintype H] (s : ROffState H) :
    (rOffStateBits H).size s ≤ rOffCount s * rOffUnitSize H + 2 := by
  induction s with
  | nil => simp only [rOffStateBits, lsize_nil, rOffCount, List.map_nil, List.sum_nil, zero_mul, zero_add, le_refl]
  | cons f s ih =>
    have h₁ := finTypeBits_size_le H f.1
    have h₂ := lsize_le_of_forall (finTypeBits H) (finBitEncodingUniformBound (Fintype.card H))
      f.2 (fun a _ => finTypeBits_size_le H a)
    simp only [rOffStateBits, rOffFrameBits, listBitEncoding_size_cons', prodBitEncoding_size,
      rOffCount_cons, rOffUnitSize] at ih ⊢
    nlinarith

variable (H : Type) [Group H] [Fintype H]
  (step : Program (ROffState H × ROffTok H) (ROffState H)
    (prodBitEncoding (rOffStateBits H) (rOffTokBits H)) (rOffStateBits H))

/-- The input tokens are already in the order in which the stack reads them. -/
def rOffFoldP (hs : ∀ s t, step.run (s, t) = rOffStep s t) :
    Program (List (ROffTok H)) (ROffState H) (listBitEncoding (rOffTokBits H)) (rOffStateBits H) :=
  let _ := hs
  (boundedFold (rOffStateBits H) (rOffTokBits H) step [] (rOffUnitSize H) 1).comp
    ((constant _ _ []).fanout (Program.identity _))

theorem rOffFoldP_run (hs : ∀ s t, step.run (s, t) = rOffStep s t) (l : List (ROffTok H)) :
    (rOffFoldP H step hs).run l = l.foldl rOffStep [] := by
  have hfun : (fun s t => step.run (s, t)) = rOffStep := funext fun s => funext (hs s)
  simp only [rOffFoldP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run]
  · rw [hfun]
  intro consumed remaining h
  unfold stateAfter
  rw [hfun, prodBitEncoding_size, pow_one]
  dsimp only
  refine (rOffState_size _).trans ?_
  have hc := rOffFold_count consumed []
  rw [show rOffCount ([] : ROffState H) = 0 from rfl, zero_add] at hc
  have hl := lsize_ge_length (rOffTokBits H) l
  have hlen := congrArg List.length h
  rw [List.length_append] at hlen
  have hm : 2 ≤ rOffUnitSize H := by unfold rOffUnitSize; omega
  calc
    _ ≤ (rOffCount (consumed.foldl rOffStep []) + 1) * rOffUnitSize H := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left hm _
    _ ≤ _ := by
      rw [Nat.mul_comm]
      apply Nat.mul_le_mul_left
      omega


end SymPlGH.Paper.Section14Record
