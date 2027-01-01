module

public import SymPlGH.Even.Direct.IdWordDecoOps
public import SymPlGH.Even.Direct.Compile.CompileProgramCutBounds
public import SymPlGH.Even.Direct.Replay.ReplayProps

/-!
# The sizes along the reconstruction on the decorated program

See Lemma 14.34. A cut copies only the partial nodes and returns full subtrees by address, and a repetition
of `k` blocks costs `O(log(1+k))` new instructions with the earlier blocks shared. For every decorated program with
depths at most `H` and numbers of at most `m` bits (`DepthLE`, `FOK`), a subword writes at most `2 H + 2` nodes and
keeps both bounds (`idSliceD_props`, from `piece_props`), a repetition writes two nodes and raises the
depth bound by two per bit of its count (`repD_props`), a chain two nodes and one level per identifier (`chainD_props`),
a concatenation of slices `2 H + 4` nodes and two levels per slice (`slicesNodeD_props`), and one record of the
reconstruction is bounded accordingly (`idRecD_props`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

open SymPlGH SymPlGH.Record.Direct SymPlGH.Record.Direct.CompileProg DecoProgram

/-- The numbers of a node have at most `m` bits. -/
def NodeBitsOK (m : ℕ) (x : DecoNode) : Prop :=
  natBitEncoding.size (decoNodeCode x).2.1 ≤ m ∧ natBitEncoding.size (decoNodeCode x).2.2.1 ≤ m ∧
    natBitEncoding.size (decoNodeCode x).2.2.2.1 ≤ m

/-- Pushing a bounded node keeps the number bound. -/
theorem fOK_push {m : ℕ} {ps : DecoProgram} (h : FOK m ps) {x : DecoNode} (hx : NodeBitsOK m x) : FOK m (push ps x).1 :=
  h.append fun y hy => by rw [List.mem_singleton.mp hy]; exact hx

/-- The bit size of zero is at most any `m`. -/
theorem nsz_zero (m : ℕ) : natBitEncoding.size 0 ≤ m := (nsz_le_self 0).trans (Nat.zero_le _)

/-- The empty node is bounded. -/
theorem nodeOK_empty (m : ℕ) : NodeBitsOK m .empty := ⟨nsz_zero m, nsz_zero m, nsz_zero m⟩

/-- An identifier letter with a bounded identifier is bounded. -/
theorem nodeOK_letter {m c : ℕ} (hc : natBitEncoding.size c ≤ m) : NodeBitsOK m (idLetter c) :=
  ⟨nsz_zero m, hc, nsz_zero m⟩

/-- A concatenation of bounded addresses is bounded. -/
theorem nodeOK_cat {m a b : ℕ} (ha : natBitEncoding.size a ≤ m) (hb : natBitEncoding.size b ≤ m) :
    NodeBitsOK m (.cat a b) := ⟨ha, hb, nsz_zero m⟩

/-- A dual of a bounded address is bounded. -/
theorem nodeOK_dual {m a : ℕ} (ha : natBitEncoding.size a ≤ m) : NodeBitsOK m (.dual a) := ⟨ha, nsz_zero m, nsz_zero m⟩

/-- A number at most `m` has bit size at most `m`. -/
alias nsz_le_of_le := SymPlGH.Record.Direct.CompileProg.size_le_of_le

/-- A pushed letter has depth zero. -/
theorem depth_push_letter (ps : DecoProgram) (c : ℕ) : depth (push ps (idLetter c)).1 ps.length = 0 := by
  rw [push, depth, node_push]
  rfl

/-! ## Pushes -/

/-- Pushing a concatenation keeps the length, depth and number bounds. -/
theorem push_props_cat {ps : DecoProgram} {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps) (a b : ℕ)
    (ha : natBitEncoding.size a ≤ m) (hb : natBitEncoding.size b ≤ m) (hm : ps.length ≤ m) :
    (push ps (.cat a b)).1.length = ps.length + 1 ∧ DepthLE (push ps (.cat a b)).1 (H + 1) ∧
      depth (push ps (.cat a b)).1 (push ps (.cat a b)).2 ≤ max (depth ps a) (depth ps b) + 1 ∧
      FOK m (push ps (.cat a b)).1 ∧ natBitEncoding.size (push ps (.cat a b)).2 ≤ m :=
  ⟨length_push _ _, depthLE_push hH _, depth_push_cat ps a b, fOK_push hF (nodeOK_cat ha hb), nsz_le_of_le hm⟩

/-- Pushing a dual keeps the length, depth and number bounds. -/
theorem push_props_dual {ps : DecoProgram} {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps) (a : ℕ)
    (ha : natBitEncoding.size a ≤ m) (hm : ps.length ≤ m) :
    (push ps (.dual a)).1.length = ps.length + 1 ∧ DepthLE (push ps (.dual a)).1 (H + 1) ∧
      depth (push ps (.dual a)).1 (push ps (.dual a)).2 ≤ depth ps a + 1 ∧
      FOK m (push ps (.dual a)).1 ∧ natBitEncoding.size (push ps (.dual a)).2 ≤ m :=
  ⟨length_push _ _, depthLE_push hH _, depth_push_unary ps _ a (Or.inl rfl), fOK_push hF (nodeOK_dual ha),
    nsz_le_of_le hm⟩

/-- Pushing a leaf keeps the length, depth and number bounds. -/
theorem push_props_leaf {ps : DecoProgram} {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps) {x : DecoNode}
    (hx : x = .empty ∨ ∃ c, x = idLetter c) (hxm : NodeBitsOK m x) (hm : ps.length ≤ m) :
    (push ps x).1.length = ps.length + 1 ∧ DepthLE (push ps x).1 H ∧ depth (push ps x).1 (push ps x).2 = 0 ∧
      FOK m (push ps x).1 ∧ natBitEncoding.size (push ps x).2 ≤ m := by
  have h0 : depth (push ps x).1 ps.length = 0 := by
    rcases hx with rfl | ⟨c, rfl⟩
    · exact depth_push_empty ps
    · exact depth_push_letter ps c
  exact ⟨length_push _ _, depthLE_push_of hH _ (by rw [h0]; omega), h0, fOK_push hF hxm, nsz_le_of_le hm⟩

/-! ## Subwords -/

/-- The identifier slice keeps the length, depth and number bounds. -/
theorem idSliceD_props (ps : DecoProgram) (i s l : ℕ) {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps)
    (hm : ps.length + 2 * H + 3 ≤ m) (hi : natBitEncoding.size i ≤ m) (hs : natBitEncoding.size s ≤ m)
    (hl : natBitEncoding.size l ≤ m) :
    (∃ extra, (idSliceD ps i s l).1 = ps ++ extra) ∧ (idSliceD ps i s l).1.length ≤ ps.length + 2 * H + 2 ∧
      DepthLE (idSliceD ps i s l).1 H ∧ depth (idSliceD ps i s l).1 (idSliceD ps i s l).2 ≤ H ∧
      FOK m (idSliceD ps i s l).1 ∧
      natBitEncoding.size (idSliceD ps i s l).2 ≤ m := by
  obtain ⟨⟨e1, he1, hl1⟩, hD1, -, hF1, hs1⟩ := piece_props ps i s false hH hF (by omega) hi hs
  have hlen1 : (piece ps i s false).1.length ≤ ps.length + H + 1 := by rw [he1, List.length_append]; omega
  obtain ⟨⟨e2, he2, hl2⟩, hD2, hd2, hF2, hs2⟩ := piece_props _ _ l true hD1 hF1 (by omega) hs1 hl
  refine ⟨⟨e1 ++ e2, by unfold idSliceD; rw [he2, he1, List.append_assoc]⟩, ?_, hD2, hd2, hF2, hs2⟩
  unfold idSliceD
  rw [he2, List.length_append]
  omega

/-- The slice node keeps the length, depth and number bounds. -/
theorem sliceNodeD_props (ps : DecoProgram) (root : ℕ) (sl : ℕ × ℕ × Bool) {H m : ℕ} (hH : DepthLE ps H)
    (hF : FOK m ps) (hm : ps.length + 2 * H + 3 ≤ m) (hr : natBitEncoding.size root ≤ m)
    (hs : natBitEncoding.size sl.1 ≤ m) (hl : natBitEncoding.size sl.2.1 ≤ m) :
    (∃ extra, (sliceNodeD ps root sl).1 = ps ++ extra) ∧ (sliceNodeD ps root sl).1.length ≤ ps.length + 2 * H + 3 ∧
      DepthLE (sliceNodeD ps root sl).1 (H + 1) ∧ depth (sliceNodeD ps root sl).1 (sliceNodeD ps root sl).2 ≤ H + 1 ∧
      FOK m (sliceNodeD ps root sl).1 ∧ natBitEncoding.size (sliceNodeD ps root sl).2 ≤ m := by
  obtain ⟨⟨e, he⟩, hlen, hD, hd, hF', hs'⟩ := idSliceD_props ps root sl.1 sl.2.1 hH hF hm hr hs hl
  unfold sliceNodeD
  by_cases hρ : sl.2.2
  · simp only [hρ, ↓reduceIte]
    obtain ⟨p1, p2, p3, p4, p5⟩ := push_props_dual hD hF' (idSliceD ps root sl.1 sl.2.1).2 hs' (by omega)
    exact ⟨⟨e ++ [.dual _], by rw [push, he, List.append_assoc]⟩, by omega, p2, by omega, p4, p5⟩
  · simp only [hρ, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨e, he⟩, by omega, hD.mono (by omega), by omega, hF', hs'⟩

/-- The slices step keeps the length, depth and number bounds. -/
theorem slicesStepD_props (root : ℕ) (ps : DecoProgram) (acc : ℕ) (sl : ℕ × ℕ × Bool) {H m : ℕ} (hH : DepthLE ps H)
    (hF : FOK m ps) (hm : ps.length + 2 * H + 4 ≤ m) (hr : natBitEncoding.size root ≤ m)
    (ha : natBitEncoding.size acc ≤ m) (hs : natBitEncoding.size sl.1 ≤ m) (hl : natBitEncoding.size sl.2.1 ≤ m) :
    (∃ extra, (slicesStepD root (ps, acc) sl).1 = ps ++ extra) ∧
      (slicesStepD root (ps, acc) sl).1.length ≤ ps.length + 2 * H + 4 ∧
      DepthLE (slicesStepD root (ps, acc) sl).1 (H + 2) ∧
      FOK m (slicesStepD root (ps, acc) sl).1 ∧ natBitEncoding.size (slicesStepD root (ps, acc) sl).2 ≤ m := by
  have e0 : slicesStepD root (ps, acc) sl = push (sliceNodeD ps root sl).1 (.cat acc (sliceNodeD ps root sl).2) := rfl
  rw [e0]
  obtain ⟨⟨e, he⟩, hlen, hD, -, hF', hs'⟩ := sliceNodeD_props ps root sl hH hF (by omega) hr hs hl
  obtain ⟨p1, p2, -, p4, p5⟩ := push_props_cat hD hF' acc (sliceNodeD ps root sl).2 ha hs' (by omega)
  exact ⟨⟨e ++ [.cat acc (sliceNodeD ps root sl).2], by rw [push, he, List.append_assoc]⟩, by omega, p2, p4, p5⟩

/-- The slices node keeps the length, depth and number bounds. -/
theorem slicesNodeD_props (root : ℕ) {m : ℕ} (hr : natBitEncoding.size root ≤ m) :
    ∀ (sls : List (ℕ × ℕ × Bool)) (ps : DecoProgram) (acc H : ℕ), DepthLE ps H → FOK m ps →
      natBitEncoding.size acc ≤ m → (∀ sl ∈ sls, natBitEncoding.size sl.1 ≤ m ∧ natBitEncoding.size sl.2.1 ≤ m) →
      ps.length + sls.length * (2 * (H + 2 * sls.length) + 4) + 2 * (H + 2 * sls.length) + 4 ≤ m →
      (∃ extra, (slicesNodeD ps root acc sls).1 = ps ++ extra) ∧
        (slicesNodeD ps root acc sls).1.length ≤ ps.length + sls.length * (2 * (H + 2 * sls.length) + 4) ∧
        DepthLE (slicesNodeD ps root acc sls).1 (H + 2 * sls.length) ∧ FOK m (slicesNodeD ps root acc sls).1 ∧
        natBitEncoding.size (slicesNodeD ps root acc sls).2 ≤ m
  | [], ps, acc, H, hH, hF, ha, _, _ => ⟨⟨[], by simp [slicesNodeD]⟩, by simp [slicesNodeD], by simpa [slicesNodeD],
      hF, ha⟩
  | sl :: rest, ps, acc, H, hH, hF, ha, hsl, hm => by
      obtain ⟨hs, hl⟩ := hsl sl List.mem_cons_self
      simp only [List.length_cons] at hm
      have hX : 2 * (H + 2 * (rest.length + 1)) + 4 = 2 * (H + 2 + 2 * rest.length) + 4 := by ring
      have hXH : 2 * H + 4 ≤ 2 * (H + 2 * (rest.length + 1)) + 4 := by omega
      have hY : (rest.length + 1) * (2 * (H + 2 * (rest.length + 1)) + 4) =
          rest.length * (2 * (H + 2 * (rest.length + 1)) + 4) + (2 * (H + 2 * (rest.length + 1)) + 4) := by ring
      obtain ⟨⟨e1, he1⟩, l1, d1, f1, s1⟩ := slicesStepD_props root ps acc sl hH hF (by omega) hr ha hs hl
      obtain ⟨⟨e2, he2⟩, l2, d2, f2, s2⟩ := slicesNodeD_props root hr rest (slicesStepD root (ps, acc) sl).1
        (slicesStepD root (ps, acc) sl).2 (H + 2) d1 f1 s1 (fun x hx => hsl x (List.mem_cons_of_mem sl hx))
        (by rw [← hX]; omega)
      have e : slicesNodeD ps root acc (sl :: rest) =
          slicesNodeD (slicesStepD root (ps, acc) sl).1 root (slicesStepD root (ps, acc) sl).2 rest := rfl
      rw [e]
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, ?_, ?_, f2, s2⟩
      · simp only [List.length_cons]
        rw [hY]
        rw [← hX] at l2
        omega
      · simp only [List.length_cons]
        exact d2.mono (by omega)

/-! ## Repetitions and chains -/

/-- The repetition step keeps the length, depth and number bounds. -/
theorem repStepD_props (a : ℕ) (q : DecoProgram × ℕ) (b : Bool) {H m : ℕ} (hH : DepthLE q.1 H) (hF : FOK m q.1)
    (hm : q.1.length + 2 ≤ m) (ha : natBitEncoding.size a ≤ m) (hq : natBitEncoding.size q.2 ≤ m) :
    (∃ extra, (repStepD a q b).1 = q.1 ++ extra) ∧ (repStepD a q b).1.length ≤ q.1.length + 2 ∧
      DepthLE (repStepD a q b).1 (H + 2) ∧ FOK m (repStepD a q b).1 ∧ natBitEncoding.size (repStepD a q b).2 ≤ m := by
  obtain ⟨p1, p2, -, p4, p5⟩ := push_props_cat hH hF q.2 q.2 hq hq (by omega)
  unfold repStepD
  cases b
  · exact ⟨⟨[.cat q.2 q.2], rfl⟩, by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
      p2.mono (by omega), p4, p5⟩
  · obtain ⟨r1, r2, -, r4, r5⟩ := push_props_cat p2 p4 (push q.1 (.cat q.2 q.2)).2 a p5 ha (by omega)
    exact ⟨⟨[.cat q.2 q.2, .cat q.1.length a], by simp [push]⟩, by simp only [↓reduceIte]; omega, r2, r4, r5⟩

/-- Folding the repetition step keeps the length, depth and number bounds. -/
theorem foldl_repStepD_props (a : ℕ) {m : ℕ} (ha : natBitEncoding.size a ≤ m) :
    ∀ (bs : List Bool) (q : DecoProgram × ℕ) (H : ℕ), DepthLE q.1 H → FOK m q.1 → natBitEncoding.size q.2 ≤ m →
      q.1.length + 2 * bs.length + 2 ≤ m →
      (∃ extra, (bs.foldl (repStepD a) q).1 = q.1 ++ extra) ∧
        (bs.foldl (repStepD a) q).1.length ≤ q.1.length + 2 * bs.length ∧
        DepthLE (bs.foldl (repStepD a) q).1 (H + 2 * bs.length) ∧ FOK m (bs.foldl (repStepD a) q).1 ∧
        natBitEncoding.size (bs.foldl (repStepD a) q).2 ≤ m
  | [], q, H, hH, hF, hq, _ => ⟨⟨[], by simp⟩, by simp, by simpa using hH, hF, hq⟩
  | b :: bs, q, H, hH, hF, hq, hm => by
      simp only [List.length_cons] at hm
      obtain ⟨⟨e1, he1⟩, l1, d1, f1, s1⟩ := repStepD_props a q b hH hF (by omega) ha hq
      obtain ⟨⟨e2, he2⟩, l2, d2, f2, s2⟩ := foldl_repStepD_props a ha bs (repStepD a q b) (H + 2) d1 f1 s1 (by omega)
      rw [List.foldl_cons]
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, ?_, d2.mono ?_, f2, s2⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega

/-- **A repetition by doubling writes two nodes and two levels per bit of its count.** -/
theorem repD_props (ps : DecoProgram) (a n : ℕ) {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps)
    (hm : ps.length + 2 * n.bits.length + 3 ≤ m) (ha : natBitEncoding.size a ≤ m) :
    (∃ extra, (repD ps a n).1 = ps ++ extra) ∧ (repD ps a n).1.length ≤ ps.length + 2 * n.bits.length + 1 ∧
      DepthLE (repD ps a n).1 (H + 2 * n.bits.length) ∧ FOK m (repD ps a n).1 ∧
      natBitEncoding.size (repD ps a n).2 ≤ m := by
  obtain ⟨p1, p2, -, p4, p5⟩ := push_props_leaf hH hF (Or.inl rfl) (nodeOK_empty m) (by omega)
  obtain ⟨⟨e, he⟩, l1, d1, f1, s1⟩ := foldl_repStepD_props a ha n.bits.reverse (push ps .empty) H p2 p4 p5
    (by rw [List.length_reverse]; omega)
  rw [List.length_reverse] at l1 d1
  exact ⟨⟨[.empty] ++ e, by unfold repD; rw [he, push, List.append_assoc]⟩, by unfold repD; omega, d1, f1, s1⟩

/-- The chain step keeps the length, depth and number bounds. -/
theorem chainStepD_props (q : DecoProgram × ℕ) (x : ℕ) {H m : ℕ} (hH : DepthLE q.1 H) (hF : FOK m q.1)
    (hm : q.1.length + 2 ≤ m) (hx : natBitEncoding.size x ≤ m) (hq : natBitEncoding.size q.2 ≤ m) :
    (∃ extra, (chainStepD q x).1 = q.1 ++ extra) ∧ (chainStepD q x).1.length = q.1.length + 2 ∧
      DepthLE (chainStepD q x).1 (H + 1) ∧ FOK m (chainStepD q x).1 ∧ natBitEncoding.size (chainStepD q x).2 ≤ m := by
  obtain ⟨p1, p2, -, p4, p5⟩ := push_props_leaf hH hF (Or.inr ⟨x, rfl⟩) (nodeOK_letter hx) (by omega)
  obtain ⟨r1, r2, -, r4, r5⟩ := push_props_cat p2 p4 q.2 (push q.1 (idLetter x)).2 hq p5 (by omega)
  exact ⟨⟨[idLetter x, .cat q.2 q.1.length], by simp [chainStepD, push]⟩, by unfold chainStepD; omega, r2, r4, r5⟩

/-- Folding the chain step keeps the length, depth and number bounds. -/
theorem foldl_chainStepD_props {m : ℕ} : ∀ (l : List ℕ) (q : DecoProgram × ℕ) (H : ℕ), DepthLE q.1 H → FOK m q.1 →
    natBitEncoding.size q.2 ≤ m → (∀ x ∈ l, natBitEncoding.size x ≤ m) → q.1.length + 2 * l.length + 2 ≤ m →
    (∃ extra, (l.foldl chainStepD q).1 = q.1 ++ extra) ∧ (l.foldl chainStepD q).1.length = q.1.length + 2 * l.length ∧
      DepthLE (l.foldl chainStepD q).1 (H + l.length) ∧ FOK m (l.foldl chainStepD q).1 ∧
      natBitEncoding.size (l.foldl chainStepD q).2 ≤ m
  | [], q, H, hH, hF, hq, _, _ => ⟨⟨[], by simp⟩, by simp, by simpa using hH, hF, hq⟩
  | x :: l, q, H, hH, hF, hq, hl, hm => by
      simp only [List.length_cons] at hm
      obtain ⟨⟨e1, he1⟩, l1, d1, f1, s1⟩ := chainStepD_props q x hH hF (by omega) (hl x List.mem_cons_self) hq
      obtain ⟨⟨e2, he2⟩, l2, d2, f2, s2⟩ := foldl_chainStepD_props l (chainStepD q x) (H + 1) d1 f1 s1
        (fun y hy => hl y (List.mem_cons_of_mem x hy)) (by omega)
      rw [List.foldl_cons]
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, ?_, d2.mono ?_, f2, s2⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega

/-- **A chain of identifiers writes two nodes and one level per identifier.** -/
theorem chainD_props (ps : DecoProgram) (l : List ℕ) {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps)
    (hl : ∀ x ∈ l, natBitEncoding.size x ≤ m) (hm : ps.length + 2 * l.length + 3 ≤ m) :
    (∃ extra, (chainD ps l).1 = ps ++ extra) ∧ (chainD ps l).1.length = ps.length + 2 * l.length + 1 ∧
      DepthLE (chainD ps l).1 (H + l.length) ∧ FOK m (chainD ps l).1 ∧ natBitEncoding.size (chainD ps l).2 ≤ m := by
  obtain ⟨p1, p2, -, p4, p5⟩ := push_props_leaf hH hF (Or.inl rfl) (nodeOK_empty m) (by omega)
  obtain ⟨⟨e, he⟩, l1, d1, f1, s1⟩ := foldl_chainStepD_props l (push ps .empty) H p2 p4 p5 hl (by omega)
  exact ⟨⟨[.empty] ++ e, by unfold chainD; rw [he, push, List.append_assoc]⟩, by unfold chainD; omega, d1, f1, s1⟩

/-! ## One record -/

/-- **The numbers of a record**: at most `E` bits in a repeated width or count, at most `E` slices, and the numbers
read off the word of at most `m` bits. -/
def RecBitsOK (m E : ℕ) : MRecord → Prop
  | .iso w _ _ => w.bits.length ≤ E
  | .move l s _ => natBitEncoding.size l ≤ m ∧ natBitEncoding.size s ≤ m
  | .batch k sl => k.bits.length ≤ E ∧ sl.length ≤ E ∧
      ∀ y ∈ sl, natBitEncoding.size y.1 ≤ m ∧ natBitEncoding.size y.2.1 ≤ m

/-- Record bit bounds hold for every larger bound. -/
theorem RecBitsOK.mono {m m' E : ℕ} (hm : m ≤ m') : ∀ {x : MRecord}, RecBitsOK m E x → RecBitsOK m' E x
  | .iso _ _ _, h => h
  | .move _ _ _, h => ⟨le_trans h.1 hm, le_trans h.2 hm⟩
  | .batch _ _, h => ⟨h.1, h.2.1, fun y hy => ⟨le_trans (h.2.2 y hy).1 hm, le_trans (h.2.2 y hy).2 hm⟩⟩

/-- The nodes written by a record, uniformly. -/
def recNodesD (H E B : ℕ) : ℕ := E * (2 * (H + 2 * E) + 4) + 2 * E + 2 * B + 2 * H + 6

/-- The growth of the depth bound at a record, uniformly. -/
def recDepthD (E B : ℕ) : ℕ := 4 * E + B + 2

/-- The isolated identifiers are at most `c + w`. -/
theorem isoIds_le (c w : ℕ) (ρ : Bool) : ∀ x ∈ isoIds c w ρ, x ≤ c + w := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at ht
  split_ifs
  · have := Nat.min_le_left t (w - 1 - t)
    omega
  · omega

/-- The isolated count is at most `w`. -/
theorem isoCount_le (w : ℕ) (ρ : Bool) : isoCount w ρ ≤ w := by
  unfold isoCount
  split_ifs <;> omega

/-- **One record of the reconstruction on the decorated program** writes at most `recNodesD` nodes, raises the depth
bound by at most `recDepthD`, keeps the bound on the numbers and uses at most `B` identifiers. -/
theorem idRecD_props (B : ℕ) (st : IdStD) (x : MRecord) {H m E : ℕ} (hH : DepthLE st.1 H) (hF : FOK m st.1)
    (hr : natBitEncoding.size st.2.1 ≤ m) (hc : natBitEncoding.size (st.2.2 + B) ≤ m) (hx : RecBitsOK m E x)
    (hm : st.1.length + recNodesD H E B + 2 * (H + recDepthD E B) + 8 ≤ m) :
    (idRecD B st x).1.length ≤ st.1.length + recNodesD H E B ∧ DepthLE (idRecD B st x).1 (H + recDepthD E B) ∧
      FOK m (idRecD B st x).1 ∧ natBitEncoding.size (idRecD B st x).2.1 ≤ m ∧ (idRecD B st x).2.2 ≤ st.2.2 + B := by
  obtain ⟨ps, root, c⟩ := st
  simp only at hH hF hr hc hm ⊢
  unfold recNodesD recDepthD at hm ⊢
  cases x with
  | iso w ρ b =>
      have hw : w.bits.length ≤ E := hx
      cases b with
      | true =>
          obtain ⟨u1, u2, -, u4, u5⟩ := push_props_leaf hH hF (Or.inr ⟨0, rfl⟩) (nodeOK_letter (nsz_zero m))
            (by omega)
          obtain ⟨-, q1, q2, q4, q5⟩ := repD_props (push ps (idLetter 0)).1 (push ps (idLetter 0)).2 w u2 u4
            (by omega) u5
          obtain ⟨r1, r2, -, r4, r5⟩ := push_props_cat q2 q4 root (repD (push ps (idLetter 0)).1
            (push ps (idLetter 0)).2 w).2 hr q5 (by omega)
          simp only [idRecD]
          refine ⟨by omega, r2.mono (by omega), r4, r5, by omega⟩
      | false =>
          have hl : (isoIds c (min w B) ρ).length = min w B := length_isoIds _ _ _
          have hmin := Nat.min_le_right w B
          have hids : ∀ y ∈ isoIds c (min w B) ρ, natBitEncoding.size y ≤ m := fun y hy =>
            (natBitEncoding_size_mono (le_trans (isoIds_le c (min w B) ρ y hy) (by omega))).trans hc
          obtain ⟨-, q1, q2, q4, q5⟩ := chainD_props ps (isoIds c (min w B) ρ) hH hF hids (by omega)
          obtain ⟨r1, r2, -, r4, r5⟩ := push_props_cat q2 q4 root (chainD ps (isoIds c (min w B) ρ)).2 hr q5
            (by omega)
          simp only [idRecD]
          have := isoCount_le (min w B) ρ
          refine ⟨by omega, r2.mono (by omega), r4, r5, by omega⟩
  | move l s ρ =>
      obtain ⟨hl, hs⟩ := hx
      obtain ⟨-, q1, q2, -, q4, q5⟩ := sliceNodeD_props ps root (s, l, ρ) hH hF (by omega) hr hs hl
      obtain ⟨r1, r2, -, r4, r5⟩ := push_props_cat q2 q4 root (sliceNodeD ps root (s, l, ρ)).2 hr q5 (by omega)
      simp only [idRecD]
      refine ⟨by omega, r2.mono (by omega), r4, r5, by omega⟩
  | batch k sl =>
      obtain ⟨hk, hsl, hsls⟩ := hx
      have hmul : sl.length * (2 * (H + 2 * sl.length) + 4) ≤ E * (2 * (H + 2 * E) + 4) :=
        Nat.mul_le_mul hsl (by omega)
      obtain ⟨e1, e2, -, e4, e5⟩ := push_props_leaf hH hF (Or.inl rfl) (nodeOK_empty m) (by omega)
      obtain ⟨-, b1, b2, b4, b5⟩ := slicesNodeD_props root hr sl (push ps .empty).1 (push ps .empty).2 H e2 e4 e5
        hsls (by omega)
      obtain ⟨-, q1, q2, q4, q5⟩ := repD_props (slicesNodeD (push ps .empty).1 root (push ps .empty).2 sl).1
        (slicesNodeD (push ps .empty).1 root (push ps .empty).2 sl).2 k b2 b4 (by omega) b5
      obtain ⟨r1, r2, -, r4, r5⟩ := push_props_cat q2 q4 root (repD (slicesNodeD (push ps .empty).1 root
        (push ps .empty).2 sl).1 (slicesNodeD (push ps .empty).1 root (push ps .empty).2 sl).2 k).2 hr q5 (by omega)
      simp only [idRecD]
      refine ⟨by omega, r2.mono (by omega), r4, r5, by omega⟩

/-- **The reconstruction over records**: after `j` records with numbers bounded by `E`, depths at most
`H + j recDepthD`, at most `j recNodesD` new nodes, at most `j B` new identifiers. -/
theorem foldl_idRecD_props (B E : ℕ) {m : ℕ} : ∀ (rs : List MRecord) (st : IdStD) (H : ℕ), DepthLE st.1 H →
    FOK m st.1 → natBitEncoding.size st.2.1 ≤ m → (∀ x ∈ rs, RecBitsOK m E x) →
    natBitEncoding.size st.2.2 + (rs.length + 1) * (B + 1) ≤ m →
    st.1.length + rs.length * recNodesD (H + rs.length * recDepthD E B) E B +
      2 * (H + (rs.length + 1) * recDepthD E B) + 8 ≤ m →
    (rs.foldl (idRecD B) st).1.length ≤ st.1.length + rs.length * recNodesD (H + rs.length * recDepthD E B) E B ∧
      DepthLE (rs.foldl (idRecD B) st).1 (H + rs.length * recDepthD E B) ∧ FOK m (rs.foldl (idRecD B) st).1 ∧
      natBitEncoding.size (rs.foldl (idRecD B) st).2.1 ≤ m ∧ (rs.foldl (idRecD B) st).2.2 ≤ st.2.2 + rs.length * B
  | [], st, H, hH, hF, hr, _, _, _ => ⟨by simp, by simpa using hH, hF, hr, by simp⟩
  | x :: rs, st, H, hH, hF, hr, hx, hc, hm => by
      simp only [List.length_cons] at hc hm
      have hB := nsz_le_self B
      have hsum := natBitEncoding_size_add_le st.2.2 B
      have hcm : (rs.length + 1 + 1) * (B + 1) = (rs.length + 1) * (B + 1) + (B + 1) := by ring
      have hc' : natBitEncoding.size (st.2.2 + B) ≤ m := by omega
      have hmono : recNodesD H E B ≤ recNodesD (H + (rs.length + 1) * recDepthD E B) E B := by
        unfold recNodesD
        have : E * (2 * (H + 2 * E) + 4) ≤ E * (2 * (H + (rs.length + 1) * recDepthD E B + 2 * E) + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hmul : (rs.length + 1) * recNodesD (H + (rs.length + 1) * recDepthD E B) E B =
          rs.length * recNodesD (H + (rs.length + 1) * recDepthD E B) E B +
            recNodesD (H + (rs.length + 1) * recDepthD E B) E B := by ring
      have hmulD : (rs.length + 1 + 1) * recDepthD E B = (rs.length + 1) * recDepthD E B + recDepthD E B := by ring
      have hD1 : recDepthD E B ≤ (rs.length + 1) * recDepthD E B := Nat.le_mul_of_pos_left _ (by omega)
      obtain ⟨l1, d1, f1, s1, c1⟩ := idRecD_props B st x hH hF hr hc' (hx x List.mem_cons_self) (by omega)
      have hHH : H + recDepthD E B + rs.length * recDepthD E B = H + (rs.length + 1) * recDepthD E B := by ring
      have hHH2 : H + recDepthD E B + (rs.length + 1) * recDepthD E B = H + (rs.length + 1 + 1) * recDepthD E B := by
        ring
      have hs1 : natBitEncoding.size (idRecD B st x).2.2 ≤ natBitEncoding.size (st.2.2 + B) :=
        natBitEncoding_size_mono c1
      have hm1 : (idRecD B st x).1.length + rs.length * recNodesD (H + recDepthD E B + rs.length * recDepthD E B) E B +
          2 * (H + recDepthD E B + (rs.length + 1) * recDepthD E B) + 8 ≤ m := by
        rw [hHH, hHH2]
        omega
      obtain ⟨g1, g2, g3, g4, g5⟩ := foldl_idRecD_props B E rs (idRecD B st x) (H + recDepthD E B) d1 f1 s1
        (fun y hy => hx y (List.mem_cons_of_mem x hy)) (by omega) hm1
      rw [hHH] at g1 g2
      rw [List.foldl_cons]
      simp only [List.length_cons]
      refine ⟨by omega, g2, g3, g4, ?_⟩
      have : (rs.length + 1) * B = rs.length * B + B := by ring
      omega

end SymPlGH.Algorithm.Bands
