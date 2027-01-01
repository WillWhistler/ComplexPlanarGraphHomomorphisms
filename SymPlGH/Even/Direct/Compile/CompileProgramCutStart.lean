module

public import SymPlGH.Even.Direct.Compile.CompileProgramCutBounds

/-!
# The size of a cut at a strand start

See Section 12. A cut at a strand start (`cutStart`: three cuts of the word of the
ribbon, a cut of a cut, three copies) writes at most `4H + 12` nodes into a program of depth at
most `H` and raises the depth bound by at most three; every number it writes is a number of the
program, an input number or an address of the new program (`cutStart_props`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- Pushing a copy keeps the depth and number bounds of the program. -/
theorem pushCopy_props (ps : DecoProgram) (z a : ℕ) {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps)
    (hz : natBitEncoding.size z ≤ m) (ha : natBitEncoding.size a ≤ m) (h0 : natBitEncoding.size 0 ≤ m) :
    (pushCopy ps z a).1 = ps ++ [.cat a z] ∧ (pushCopy ps z a).2 = ps.length ∧
      DepthLE (pushCopy ps z a).1 (H + 1) ∧ FOK m (pushCopy ps z a).1 := by
  refine ⟨rfl,rfl,depthLE_push hH _,hF.append fun x hx => ?_⟩
  rw [List.mem_singleton.mp hx]
  exact ⟨ha,hz,h0⟩

/-- **A cut at a strand start.** -/
theorem cutStart_props (z : ℕ) (ps : DecoProgram) (A k : ℕ) {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps)
    (hm : ps.length + 4 * H + 20 ≤ m) (hz : natBitEncoding.size z ≤ m) (hA : natBitEncoding.size A ≤ m)
    (hk : natBitEncoding.size (k + 1) ≤ m) :
    (∃ extra, (cutStart z ps A k).1 = ps ++ extra ∧ extra.length ≤ 4 * H + 12) ∧ DepthLE (cutStart z ps A k).1 (H + 3) ∧
      FOK m (cutStart z ps A k).1 ∧ (cutStart z ps A k).2.1 < (cutStart z ps A k).1.length ∧
      (cutStart z ps A k).2.2.1 < (cutStart z ps A k).1.length ∧
      (cutStart z ps A k).2.2.2 < (cutStart z ps A k).1.length := by
  have hk' : natBitEncoding.size k ≤ m := (natBitEncoding_size_mono (Nat.le_succ k)).trans hk
  have h0 : natBitEncoding.size 0 ≤ m := (nsz_le_self 0).trans (Nat.zero_le _)
  unfold cutStart
  dsimp only
  -- the first cut and its copy
  obtain ⟨⟨e1,x1,l1⟩,H1,_,F1,a1⟩ := piece_props ps A k true hH hF (by omega) hA hk'
  set p1 := piece ps A k true
  obtain ⟨c1x,c1a,HC1,FC1⟩ := pushCopy_props p1.1 z p1.2 H1 F1 hz a1 h0
  set c1 := pushCopy p1.1 z p1.2
  have len1 : c1.1.length = ps.length + e1.length + 1 := by rw [c1x, x1]; simp only [List.length_append, List.length_singleton]
  -- the second cut and its copy
  obtain ⟨⟨e2,x2,l2⟩,H2,_,F2,a2⟩ := piece_props c1.1 A (k + 1) false HC1 FC1 (by omega) hA hk
  set p2 := piece c1.1 A (k + 1) false
  obtain ⟨c2x,c2a,HC2,FC2⟩ := pushCopy_props p2.1 z p2.2 H2 F2 hz a2 h0
  set c2 := pushCopy p2.1 z p2.2
  have len2 : c2.1.length = c1.1.length + e2.length + 1 := by rw [c2x, x2]; simp only [List.length_append, List.length_singleton]
  -- the third and fourth cuts and the last copy
  obtain ⟨⟨e3,x3,l3⟩,H3,hh3,F3,a3⟩ := piece_props c2.1 A (k + 1) true HC2 FC2 (by omega) hA hk
  set p3 := piece c2.1 A (k + 1) true
  have len3 : p3.1.length = c2.1.length + e3.length := by rw [x3]; simp
  obtain ⟨⟨e4,x4,l4⟩,H4,_,F4,a4⟩ := piece_props p3.1 p3.2 k false H3 F3 (by omega) a3 hk'
  set p4 := piece p3.1 p3.2 k false
  obtain ⟨c3x,c3a,HC3,FC3⟩ := pushCopy_props p4.1 z p4.2 H4 F4 hz a4 h0
  set c3 := pushCopy p4.1 z p4.2
  have len4 : c3.1.length = p3.1.length + e4.length + 1 := by rw [c3x, x4]; simp only [List.length_append, List.length_singleton]
  have len1' : c1.2 < c1.1.length := by rw [c1a, len1, x1]; simp
  have len2' : c2.2 < c2.1.length := by rw [c2a, len2, x2]; simp
  have len3' : c3.2 < c3.1.length := by rw [c3a, len4, x4]; simp
  refine ⟨⟨e1 ++ [.cat p1.2 z] ++ e2 ++ [.cat p2.2 z] ++ e3 ++ e4 ++ [.cat p4.2 z],?_,?_⟩,HC3.mono (by omega),FC3,
    by omega,len3',by omega⟩
  · rw [c3x, x4, x3, c2x, x2, c1x, x1]
    simp
  · simp
    omega

end SymPlGH.Record.Direct.CompileProg
