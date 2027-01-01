module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPositions
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestPrograms
public import SymPlGH.Evaluation.Odd.Record.KernelWord
public import SymPlGH.Evaluation.Odd.Record.PrefixCupFibre
public import SymPlGH.Evaluation.Odd.Record.TupleProgram
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestDoubling
public import SymPlGH.Evaluation.Odd.Overlap.Programs.KernelPlaced
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.RefinementSigns

/-!
# The fibre vector after the caps and the signs of the cap blocks

Section 15 (moving its block from last to first in the list contributes the sign
(-1)^(p sum p_i) for its homogeneous parity p and the parities passed; this sign cancels in a density and
is retained for vectors), Lemma 15.23 (the state after `j` caps: each connected interval of removed
positions carries a full cup diagram; the partial overlap with `b ⊗ I` placed by graded permutation).

The fibre vector of the state after the caps of a cap system, as a function of the letters at the remaining positions
`P` of the word (`gvec`), is the sum over the assignments `x` of the word with these letters of the product of the
conjugate block coordinates of the consumed caps at `x` times the tree coordinate at `x`. A further cap on the
middle sublist `E` of `P` contracts it with the conjugate of its block spinor (`sum_star_mul_gvec`), which is the step
of the middle closure in the fibre.

The partial overlap of Lemma 15.23 of the tree state against the consumed caps carries the graded signs of the cap
blocks placed on the word (`koszulExponent` of the order of the blocks and `crossExponent` of `b ⊗ I`). A cap removing
a consecutive sublist of even parity of the remaining positions does not change their sum (`signExp_snoc`): the
inversions of its positions with earlier blocks are the earlier blocks' crossings of its positions, and a remaining
position lies before or after the whole sublist. Along the caps of a cap system the sum vanishes on every term whose
blocks are even (`signExp_eq_zero`), so the partial overlap is the fibre vector (`blockPartialOverlapC_eq_gvec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.Evaluation.Odd.Overlap.Koszul (kz crossR kz_append kz_eq_zero_of_sorted)

/-! ### The cross terms of position lists -/

/-- The cross sign with a concatenated second list is the sum of the cross signs. -/
alias crossR_append_right := SymPlGH.Evaluation.Odd.Overlap.Koszul.crossR_cons_right

/-- The cross terms of a list of positions against a list of smaller positions factor. -/
theorem crossR_eq_mul_of_lt (q : ℕ → ZMod 2) (A B : List ℕ) (h : ∀ a ∈ A, ∀ b ∈ B, b < a) :
    crossR q A B = (A.map q).sum * (B.map q).sum := by
  unfold crossR
  rw [← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  rw [ite_eq_left (h a ha b hb)]

/-- The cross terms of a list of positions against a list of larger positions vanish. -/
theorem crossR_eq_zero_of_lt (q : ℕ → ZMod 2) (A B : List ℕ) (h : ∀ a ∈ A, ∀ b ∈ B, a < b) : crossR q A B = 0 := by
  unfold crossR
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  apply List.sum_eq_zero
  intro z' hz'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz'
  rw [ite_eq_right (not_lt.mpr (h a ha b hb).le)]

/-- The positions of the word not in a list, when the list and `P` are each position once, are `P` up to order. -/
theorem filter_not_mem_perm {n : ℕ} {pos P : List ℕ} (h : (pos ++ P).Perm (List.range n)) :
    ((List.range n).filter fun p => p ∉ pos).Perm P := by
  have hnd : (pos ++ P).Nodup := h.nodup_iff.mpr List.nodup_range
  have h1 := (h.filter (fun p => decide (p ∉ pos))).symm
  rw [List.filter_append] at h1
  have hpos : pos.filter (fun p => decide (p ∉ pos)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by simpa using ha
  have hP : P.filter (fun p => decide (p ∉ pos)) = P :=
    List.filter_eq_self.mpr fun a ha => by
      simpa using fun hp => List.disjoint_of_nodup_append hnd hp ha
  rw [hpos, hP, List.nil_append] at h1
  exact h1

/-- **The cross exponent of the blocks placed on the word** is the cross term of their positions against the other
positions. -/
theorem crossExponent_eq_crossR {S : SiteAlphabet} {u : List (Fin S.types)} (x : Overlap.Assignment u) {pos P : List ℕ}
    (h : (pos ++ P).Perm (List.range u.length)) : Overlap.crossExponent x pos = crossR (Overlap.parityAt x) pos P := by
  have hnd : (pos ++ P).Nodup := h.nodup_iff.mpr List.nodup_range
  rw [← Doubling.crossR_eq_crossExponent x pos (List.Nodup.of_append_left hnd)
    (fun p hp => List.mem_range.mp (h.subset (List.mem_append_left _ hp)))]
  exact Koszul.crossR_perm _ (List.Perm.refl _) (filter_not_mem_perm h)

/-! ### The signs of the cap blocks -/

section Signs

variable {S : SiteAlphabet}

end Signs

/-! ### The fibre vector after the caps -/

section Vector

variable {S : SiteAlphabet} {m : ℕ}

/-- The letters of an assignment at positions of the word whose pieces are a word `Um` are the indices of a basis tuple
of `Um`. -/
theorem exists_wordIdx_letters {u : List (Fin S.types)} (x : Overlap.Assignment u) {E : List ℕ}
    {Um : List (Fin S.types)} (hE : E.map (fun q => u[q]?) = Um.map some) :
    ∃ a : WordIdx S.spin Um, wordIdxNats a = E.map (Overlap.letterAt x) := by
  have hlen : E.length = Um.length := by simpa using congrArg List.length hE
  refine exists_wordIdx_of_list Um _ (by rw [List.length_map, hlen]) fun r hr => ?_
  have hrE : r < E.length := by omega
  have hq : u[E[r]]? = some Um[r] := by
    have h1 := congrArg (fun l => l[r]?) hE
    simpa [List.getElem?_map, List.getElem?_eq_getElem hrE, List.getElem?_eq_getElem hr] using h1
  have hlt : E[r] < u.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hq
    simp at hq
  have hU : u[E[r]] = Um[r] := by
    rw [List.getElem?_eq_getElem hlt] at hq
    exact Option.some.inj hq
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hrE), List.getElem_map]
  simp only [Overlap.letterAt, hlt, ↓reduceDIte]
  rw [← hU]
  exact (x ⟨E[r], hlt⟩).isLt

/-- The parity of a basis tuple of the pieces at a list of positions, at the letters of an assignment there, is the sum
of the parities of the assignment at the positions. -/
theorem spinParity_eq_sum_parityAt {u : List (Fin S.types)} (x : Overlap.Assignment u) :
    ∀ (E : List ℕ) (Um : List (Fin S.types)), E.map (fun q => u[q]?) = Um.map some →
      ∀ a : WordIdx S.spin Um, wordIdxNats a = E.map (Overlap.letterAt x) →
        Spinor.Homogeneous.spinParity S.parity a = (E.map (Overlap.parityAt x)).sum
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | q :: E, b :: Um, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    change a.1.val :: wordIdxNats a.2 = Overlap.letterAt x q :: E.map (Overlap.letterAt x) at ha
    simp only [List.cons.injEq] at ha
    have hlt : q < u.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at h
      simp at h
    have hb : u[q] = b := by
      rw [List.getElem?_eq_getElem hlt] at h
      exact Option.some.inj h.1
    change S.parity b a.1.val + Spinor.Homogeneous.spinParity S.parity a.2 = _
    rw [spinParity_eq_sum_parityAt x E Um h.2 a.2 ha.2, List.map_cons, List.sum_cons, ha.1]
    simp only [Overlap.parityAt, Overlap.letterAt, hlt, ↓reduceDIte, hb]

end Vector

end SymPlGH.Evaluation.Odd.Record
