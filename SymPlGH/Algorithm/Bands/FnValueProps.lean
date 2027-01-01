module

public import SymPlGH.Algorithm.Bands.FnValueDeco
public import SymPlGH.Even.Direct.ValueWordSize

/-!
# The growth of the reconstruction on addresses on the decorated program

See Lemma 14.34. On the decorated program
every operation of the reconstruction on addresses writes boundedly many nodes, raises the depth bound by a bounded
amount and keeps the numbers of the nodes below a bound in bits (`isoD_props`, `moveD_props`, `foldl_sliceWordFD_props`,
`batchBaseD_props`, `foldl_geoBitD_props`), and so does every record (`valRecFD_props`, `foldl_valRecFD_props`): the
bounds the programs of the reconstruction need. The word of a node has at most `2 ^ d` letters, `d` its depth
(`len_le_two_pow_depth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

open SymPlGH SymPlGH.Record.Direct SymPlGH.Record.Direct.CompileProg DecoProgram

variable {B : Type}

/-- **The word of a node has at most `2 ^ d` letters**, `d` its depth. -/
theorem len_le_two_pow_depth (ps : DecoProgram) : ∀ i, len ps i ≤ 2 ^ depth ps i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  have hw := word_eq_node ps i
  unfold len
  rw [hw, depth]
  cases node ps i with
  | empty => simp [DecoNode.read]
  | letter p => simp [DecoNode.read]
  | cat l r =>
      simp only [DecoNode.read, List.length_append]
      by_cases hl : l < i
      · have h1 := ih l hl
        unfold len at h1
        by_cases hr : r < i
        · have h2 := ih r hr
          unfold len at h2
          simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
          have e1 : 2 ^ depth ps l ≤ 2 ^ max (depth ps l) (depth ps r) := Nat.pow_le_pow_right (by norm_num)
            (le_max_left _ _)
          have e2 : 2 ^ depth ps r ≤ 2 ^ max (depth ps l) (depth ps r) := Nat.pow_le_pow_right (by norm_num)
            (le_max_right _ _)
          rw [pow_succ]
          omega
        · simp only [hl, hr, ↓reduceIte, ↓reduceDIte, List.length_nil, Nat.add_zero]
          exact h1
      · by_cases hr : r < i
        · have h2 := ih r hr
          unfold len at h2
          simp only [hl, hr, ↓reduceIte, ↓reduceDIte, List.length_nil, Nat.zero_add]
          exact h2
        · simp [hl, hr]
  | dual j =>
      simp only [DecoNode.read, List.length_map, List.length_reverse]
      by_cases hj : j < i
      · have h1 := ih j hj
        unfold len at h1
        simp only [hj, ↓reduceIte, ↓reduceDIte]
        rw [pow_succ]
        omega
      · simp [hj]
  | deco h j =>
      simp only [DecoNode.read, List.length_map]
      by_cases hj : j < i
      · have h1 := ih j hj
        unfold len at h1
        simp only [hj, ↓reduceIte, ↓reduceDIte]
        rw [pow_succ]
        omega
      · simp [hj]

/-- The length of the word of a node under a depth bound `H` has at most `H + 1` bits. -/
theorem nsz_len_le {ps : DecoProgram} {H : ℕ} (hH : DepthLE ps H) (i : ℕ) :
    natBitEncoding.size (len ps i) ≤ H + 1 := by
  rw [natBitEncoding_size_eq_natSize]
  refine Nat.size_le.mpr (Nat.lt_of_le_of_lt (len_le_two_pow_depth ps i) ?_)
  exact Nat.pow_lt_pow_right (by norm_num) (by have := hH i; omega)

/-- A decoration node whose two addresses have bit size at most `m` satisfies the node bit bound. -/
theorem nodeOK_deco {m h a : ℕ} (hh : natBitEncoding.size h ≤ m) (ha : natBitEncoding.size a ≤ m) :
    NodeBitsOK m (.deco h a) := ⟨hh, ha, nsz_zero m⟩

/-- Pushing a decoration node whose addresses have bit size at most `m` onto a decorated program of
    depth at most `H` and length at most `m` adds one node, gives depth at most `H + 1` (and at
    most one more than the depth at `a` for the new address), keeps the field-size bound `m`, and
    returns an address of bit size at most `m`. -/
theorem push_props_deco {ps : DecoProgram} {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps) (h a : ℕ)
    (hh : natBitEncoding.size h ≤ m) (ha : natBitEncoding.size a ≤ m) (hm : ps.length ≤ m) :
    (push ps (.deco h a)).1.length = ps.length + 1 ∧ DepthLE (push ps (.deco h a)).1 (H + 1) ∧
      depth (push ps (.deco h a)).1 (push ps (.deco h a)).2 ≤ depth ps a + 1 ∧
      FOK m (push ps (.deco h a)).1 ∧ natBitEncoding.size (push ps (.deco h a)).2 ≤ m :=
  ⟨length_push _ _, depthLE_push hH _, depth_push_unary ps _ a (Or.inr ⟨h, rfl⟩), fOK_push hF (nodeOK_deco hh ha),
    nsz_le_of_le hm⟩

/-! ## Isolations and moves -/

/-- **An isolation writes at most `2 b + 4` nodes and raises the depth bound by `2 b + 2`**, `b` the bits of its
width. -/
theorem isoD_props (ps : DecoProgram) (root w f : ℕ) {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps)
    (hm : ps.length + 2 * w.bits.length + 5 ≤ m) (hr : natBitEncoding.size root ≤ m)
    (hf : natBitEncoding.size f ≤ m) :
    (∃ extra, (isoD ps root w f).1 = ps ++ extra) ∧ (isoD ps root w f).1.length ≤ ps.length + 2 * w.bits.length + 4 ∧
      DepthLE (isoD ps root w f).1 (H + 2 * w.bits.length + 2) ∧ FOK m (isoD ps root w f).1 ∧
      natBitEncoding.size (isoD ps root w f).2 ≤ m := by
  obtain ⟨u1, u2, -, u4, u5⟩ := push_props_leaf hH hF (x := idLetter 0) (Or.inr ⟨0, rfl⟩)
    (nodeOK_letter (nsz_zero m)) (by omega)
  obtain ⟨a1, a2, -, a4, a5⟩ := push_props_deco u2 u4 f (push ps (idLetter 0)).2 hf u5 (by omega)
  obtain ⟨⟨e3, he3⟩, l3, d3, f3, s3⟩ := repD_props (push (push ps (idLetter 0)).1 (.deco f (push ps (idLetter 0)).2)).1
    (push (push ps (idLetter 0)).1 (.deco f (push ps (idLetter 0)).2)).2 w a2 a4 (by omega) a5
  obtain ⟨c1, c2, -, c4, c5⟩ := push_props_cat d3 f3 root _ hr s3 (by omega)
  set R := repD (push (push ps (idLetter 0)).1 (.deco f (push ps (idLetter 0)).2)).1
    (push (push ps (idLetter 0)).1 (.deco f (push ps (idLetter 0)).2)).2 w with hR
  have hiso : isoD ps root w f = push R.1 (.cat root R.2) := rfl
  refine ⟨⟨[idLetter 0, .deco f ps.length] ++ e3 ++ [.cat root R.2], ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hiso, push, he3]
    simp [push]
  · rw [hiso]
    omega
  · rw [hiso]
    exact c2.mono (by omega)
  · rw [hiso]
    exact c4
  · rw [hiso]
    exact c5

/-- The decorated reversed slice only appends at most `2 * H + 3` nodes to a decorated program of
    depth at most `H`, gives depth at most `H + 1`, keeps the field-size bound `m`, and returns an
    address of bit size at most `m`. -/
theorem sliceRevD_props (ps : DecoProgram) (root s l : ℕ) (ρ : Bool) {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps)
    (hm : ps.length + 2 * H + 3 ≤ m) (hr : natBitEncoding.size root ≤ m) (hs : natBitEncoding.size s ≤ m)
    (hl : natBitEncoding.size l ≤ m) :
    (∃ extra, (sliceRevD ps root s l ρ).1 = ps ++ extra) ∧ (sliceRevD ps root s l ρ).1.length ≤ ps.length + 2 * H + 3 ∧
      DepthLE (sliceRevD ps root s l ρ).1 (H + 1) ∧ FOK m (sliceRevD ps root s l ρ).1 ∧
      natBitEncoding.size (sliceRevD ps root s l ρ).2 ≤ m := by
  obtain ⟨⟨e, he⟩, hlen, hD, -, hF', hs'⟩ := idSliceD_props ps root s l hH hF hm hr hs hl
  unfold sliceRevD
  cases ρ
  · exact ⟨⟨e, he⟩, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, hD.mono (by omega), hF', hs'⟩
  · simp only [↓reduceIte]
    obtain ⟨p1, p2, -, p4, p5⟩ := push_props_dual hD hF' (idSliceD ps root s l).2 hs' (by omega)
    exact ⟨⟨e ++ [.dual _], by rw [push, he, List.append_assoc]⟩, by omega, p2, p4, p5⟩

/-- **A move writes at most `2 H + 5` nodes and raises the depth bound by three.** -/
theorem moveD_props (ps : DecoProgram) (root l s : ℕ) (ρ : Bool) (f : ℕ) {H m : ℕ} (hH : DepthLE ps H)
    (hF : FOK m ps) (hm : ps.length + 2 * H + 5 ≤ m) (hr : natBitEncoding.size root ≤ m)
    (hs : natBitEncoding.size s ≤ m) (hl : natBitEncoding.size l ≤ m) (hf : natBitEncoding.size f ≤ m) :
    (∃ extra, (moveD ps root l s ρ f).1 = ps ++ extra) ∧ (moveD ps root l s ρ f).1.length ≤ ps.length + 2 * H + 5 ∧
      DepthLE (moveD ps root l s ρ f).1 (H + 3) ∧ FOK m (moveD ps root l s ρ f).1 ∧
      natBitEncoding.size (moveD ps root l s ρ f).2 ≤ m := by
  obtain ⟨⟨e1, he1⟩, l1, d1, f1, s1⟩ := sliceRevD_props ps root s l ρ hH hF (by omega) hr hs hl
  obtain ⟨a1, a2, -, a4, a5⟩ := push_props_deco d1 f1 f (sliceRevD ps root s l ρ).2 hf s1 (by omega)
  obtain ⟨c1, c2, -, c4, c5⟩ := push_props_cat a2 a4 root _ hr a5 (by omega)
  refine ⟨⟨e1 ++ [.deco f (sliceRevD ps root s l ρ).2, .cat root (sliceRevD ps root s l ρ).1.length], ?_⟩, ?_, c2,
    c4, c5⟩
  · unfold moveD
    rw [push, push, he1]
    simp
  · unfold moveD
    omega

/-! ## Batches -/

/-- **One slice of a batch writes at most `2 H + 5` nodes and raises the depth bound by three.** -/
theorem sliceWordFD_props (root : ℕ) (q : DecoProgram × ℕ) (x : ℕ × ℕ × Bool × ℕ) {H m : ℕ} (hH : DepthLE q.1 H)
    (hF : FOK m q.1) (hm : q.1.length + 2 * H + 5 ≤ m) (hr : natBitEncoding.size root ≤ m)
    (hq : natBitEncoding.size q.2 ≤ m) (hs : natBitEncoding.size x.1 ≤ m) (hl : natBitEncoding.size x.2.1 ≤ m)
    (hf : natBitEncoding.size x.2.2.2 ≤ m) :
    (∃ extra, (sliceWordFD root q x).1 = q.1 ++ extra) ∧ (sliceWordFD root q x).1.length ≤ q.1.length + 2 * H + 5 ∧
      DepthLE (sliceWordFD root q x).1 (H + 3) ∧ FOK m (sliceWordFD root q x).1 ∧
      natBitEncoding.size (sliceWordFD root q x).2 ≤ m := by
  obtain ⟨⟨e1, he1⟩, l1, d1, f1, s1⟩ := sliceRevD_props q.1 root x.1 x.2.1 x.2.2.1 hH hF (by omega) hr hs hl
  obtain ⟨a1, a2, -, a4, a5⟩ := push_props_deco d1 f1 x.2.2.2 _ hf s1 (by omega)
  obtain ⟨c1, c2, -, c4, c5⟩ := push_props_cat a2 a4 q.2 _ hq a5 (by omega)
  refine ⟨⟨e1 ++ [.deco x.2.2.2 (sliceRevD q.1 root x.1 x.2.1 x.2.2.1).2,
    .cat q.2 (sliceRevD q.1 root x.1 x.2.1 x.2.2.1).1.length], ?_⟩, ?_, c2, c4, c5⟩
  · unfold sliceWordFD
    rw [push, push, he1]
    simp
  · unfold sliceWordFD
    omega

/-- **The slices of a batch**: `n` slices write at most `n (2 (H + 3 n) + 5)` nodes and raise the depth bound by
`3 n`. -/
theorem foldl_sliceWordFD_props (root : ℕ) {m : ℕ} (hr : natBitEncoding.size root ≤ m) :
    ∀ (sl : List (ℕ × ℕ × Bool × ℕ)) (q : DecoProgram × ℕ) (H : ℕ), DepthLE q.1 H → FOK m q.1 →
      natBitEncoding.size q.2 ≤ m →
      (∀ x ∈ sl, natBitEncoding.size x.1 ≤ m ∧ natBitEncoding.size x.2.1 ≤ m ∧ natBitEncoding.size x.2.2.2 ≤ m) →
      q.1.length + sl.length * (2 * (H + 3 * sl.length) + 5) ≤ m →
      (∃ extra, (sl.foldl (sliceWordFD root) q).1 = q.1 ++ extra) ∧
        (sl.foldl (sliceWordFD root) q).1.length ≤ q.1.length + sl.length * (2 * (H + 3 * sl.length) + 5) ∧
        DepthLE (sl.foldl (sliceWordFD root) q).1 (H + 3 * sl.length) ∧ FOK m (sl.foldl (sliceWordFD root) q).1 ∧
        natBitEncoding.size (sl.foldl (sliceWordFD root) q).2 ≤ m
  | [], q, H, hH, hF, hq, _, _ => ⟨⟨[], by simp⟩, by simp, by simpa using hH, hF, hq⟩
  | x :: sl, q, H, hH, hF, hq, hx, hm => by
      obtain ⟨hs, hl, hf⟩ := hx x List.mem_cons_self
      simp only [List.length_cons] at hm
      have hX : 2 * (H + 3 * (sl.length + 1)) + 5 = 2 * (H + 3 + 3 * sl.length) + 5 := by ring
      have hY : (sl.length + 1) * (2 * (H + 3 * (sl.length + 1)) + 5) =
          sl.length * (2 * (H + 3 * (sl.length + 1)) + 5) + (2 * (H + 3 * (sl.length + 1)) + 5) := by ring
      obtain ⟨⟨e1, he1⟩, l1, d1, f1, s1⟩ := sliceWordFD_props root q x hH hF (by omega) hr hq hs hl hf
      obtain ⟨⟨e2, he2⟩, l2, d2, f2, s2⟩ := foldl_sliceWordFD_props root hr sl (sliceWordFD root q x) (H + 3) d1 f1 s1
        (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by rw [← hX]; omega)
      rw [List.foldl_cons]
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, ?_, ?_, f2, s2⟩
      · simp only [List.length_cons]
        rw [hY]
        rw [← hX] at l2
        omega
      · simp only [List.length_cons]
        exact d2.mono (by omega)

/-- **The word repeated by a batch**: at most `n (2 (H + 3 n) + 5) + 2 H + 4` nodes and the depth bound raised by
`3 n + 1`, `n` its slices. -/
theorem batchBaseD_props (ps : DecoProgram) (root t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) (img : Bool) {H m : ℕ}
    (hH : DepthLE ps H) (hF : FOK m ps) (hr : natBitEncoding.size root ≤ m) (ht : natBitEncoding.size t ≤ m)
    (hx : ∀ x ∈ sl, natBitEncoding.size x.1 ≤ m ∧ natBitEncoding.size x.2.1 ≤ m ∧ natBitEncoding.size x.2.2.2 ≤ m)
    (hsum : natBitEncoding.size (sl.map fun x => x.2.1).sum ≤ m) (hHm : H + 1 ≤ m)
    (hm : ps.length + sl.length * (2 * (H + 3 * sl.length) + 5) + 2 * H + 5 ≤ m) :
    (∃ extra, (batchBaseD ps root t sl img).1 = ps ++ extra) ∧
      (batchBaseD ps root t sl img).1.length ≤ ps.length + sl.length * (2 * (H + 3 * sl.length) + 5) + 2 * H + 4 ∧
      DepthLE (batchBaseD ps root t sl img).1 (H + 3 * sl.length + 1) ∧ FOK m (batchBaseD ps root t sl img).1 ∧
      natBitEncoding.size (batchBaseD ps root t sl img).2 ≤ m := by
  unfold batchBaseD
  cases img
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨p1, p2, -, p4, p5⟩ := push_props_leaf hH hF (Or.inl rfl) (nodeOK_empty m) (by omega)
    obtain ⟨⟨e, he⟩, l1, d1, f1, s1⟩ := foldl_sliceWordFD_props root hr sl (push ps .empty) H p2 p4 p5 hx
      (by omega)
    refine ⟨⟨[.empty] ++ e, by rw [he, push, List.append_assoc]⟩, by omega, d1.mono (by omega), f1, s1⟩
  · simp only [↓reduceIte]
    have hlen := nsz_len_le hH root
    have hs : natBitEncoding.size (len ps root - (sl.map fun x => x.2.1).sum) ≤ m :=
      (natBitEncoding_size_mono (Nat.sub_le _ _)).trans (by omega)
    obtain ⟨⟨e1, he1⟩, l1, d1, -, f1, s1⟩ := idSliceD_props ps root _ _ hH hF (by omega) hr hs hsum
    obtain ⟨a1, a2, -, a4, a5⟩ := push_props_deco d1 f1 t _ ht s1 (by omega)
    refine ⟨⟨e1 ++ [.deco t _], by rw [push, he1, List.append_assoc]⟩, ?_, a2.mono (by omega), a4, a5⟩
    have : 0 ≤ sl.length * (2 * (H + 3 * sl.length) + 5) := Nat.zero_le _
    omega

/-! ## Blocks of powers -/

/-- **One bit of the blocks of powers writes at most four nodes and raises the depth bound by four**; the function
program grows by composite nodes alone. -/
theorem geoBitD_props (t y : ℕ) (desc : Bool) (q : (DecoProgram × ℕ) × (List (FnNode B) × Option ℕ)) (bit : Bool)
    {H m : ℕ} (hH : DepthLE q.1.1 H) (hF : FOK m q.1.1) (hm : q.1.1.length + 4 ≤ m)
    (hq : natBitEncoding.size q.1.2 ≤ m) (hy : natBitEncoding.size y ≤ m) (ht : natBitEncoding.size t ≤ m)
    (hp : ∀ p ∈ q.2.2, natBitEncoding.size p ≤ m) :
    (∃ extra, (geoBitD t y desc q bit).1.1 = q.1.1 ++ extra) ∧ (geoBitD t y desc q bit).1.1.length ≤ q.1.1.length + 4 ∧
      DepthLE (geoBitD t y desc q bit).1.1 (H + 4) ∧ FOK m (geoBitD t y desc q bit).1.1 ∧
      natBitEncoding.size (geoBitD t y desc q bit).1.2 ≤ m := by
  obtain ⟨⟨ps, w⟩, ⟨fp, o⟩⟩ := q
  simp only at hH hF hm hq hp ⊢
  -- the word under the power
  have hA : (∃ extra, (appOD ps o w).1 = ps ++ extra) ∧ (appOD ps o w).1.length ≤ ps.length + 1 ∧
      DepthLE (appOD ps o w).1 (H + 1) ∧ FOK m (appOD ps o w).1 ∧ natBitEncoding.size (appOD ps o w).2 ≤ m := by
    cases o with
    | none => exact ⟨⟨[], by simp [appOD]⟩, by simp [appOD], hH.mono (by omega), hF, hq⟩
    | some p =>
        obtain ⟨a1, a2, -, a4, a5⟩ := push_props_deco hH hF p w (hp p rfl) hq (by omega)
        exact ⟨⟨[.deco p w], rfl⟩, by simp only [appOD]; omega, a2, a4, a5⟩
  obtain ⟨⟨eA, heA⟩, lA, dA, fA, sA⟩ := hA
  -- the doubled word
  have hD : ∃ x : DecoNode, x = (if desc then .cat (appOD ps o w).2 w else .cat w (appOD ps o w).2) ∧
      NodeBitsOK m x := by
    refine ⟨_, rfl, ?_⟩
    cases desc
    · exact nodeOK_cat hq sA
    · exact nodeOK_cat sA hq
  obtain ⟨xd, hxd, hxdm⟩ := hD
  have d1 : (push (appOD ps o w).1 xd).1.length = (appOD ps o w).1.length + 1 := length_push _ _
  have d2 : DepthLE (push (appOD ps o w).1 xd).1 (H + 2) := (depthLE_push dA _).mono le_rfl
  have d4 : FOK m (push (appOD ps o w).1 xd).1 := fOK_push fA hxdm
  have d5 : natBitEncoding.size (push (appOD ps o w).1 xd).2 ≤ m := nsz_le_of_le (by simp [push]; omega)
  unfold geoBitD
  simp only
  rw [← hxd]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨eA ++ [xd], by rw [push, heA, List.append_assoc]⟩, by omega, d2.mono (by omega), d4, d5⟩
  · simp only [↓reduceIte]
    obtain ⟨e1, e2, -, e4, e5⟩ := push_props_deco d2 d4 t (push (appOD ps o w).1 xd).2 ht d5 (by omega)
    have hE : ∃ x : DecoNode, x = (if desc then .cat (push (push (appOD ps o w).1 xd).1
        (.deco t (push (appOD ps o w).1 xd).2)).2 y else .cat y (push (push (appOD ps o w).1 xd).1
          (.deco t (push (appOD ps o w).1 xd).2)).2) ∧ NodeBitsOK m x := by
      refine ⟨_, rfl, ?_⟩
      cases desc
      · exact nodeOK_cat hy e5
      · exact nodeOK_cat e5 hy
    obtain ⟨xe, hxe, hxem⟩ := hE
    rw [← hxe]
    refine ⟨⟨eA ++ [xd, .deco t (push (appOD ps o w).1 xd).2, xe], ?_⟩, ?_, ?_, fOK_push e4 hxem, ?_⟩
    · simp only [push, heA, List.append_assoc, List.cons_append, List.nil_append]
    · simp only [push, List.length_append, List.length_singleton] at e1 d1 ⊢
      omega
    · exact (depthLE_push e2 _).mono (by omega)
    · exact nsz_le_of_le (by simp only [push, List.length_append, List.length_singleton] at e1 d1 ⊢; omega)

/-- The function-program component of one decorated geometric bit step is the power bit step
    `fpPowBit t` applied to the old function-program component. -/
theorem geoBitD_fp (t y : ℕ) (desc : Bool) (q : (DecoProgram × ℕ) × (List (FnNode B) × Option ℕ)) (bit : Bool) :
    (geoBitD t y desc q bit).2 = fpPowBit t q.2 bit := rfl

/-- The facts of a power after `j` bits from the program `fp0`, with `P` at least the length of `fp0`, the base and
the first power: composite nodes appended with addresses at most `P + 2 j`, at most two per bit, and the power at most
that address. -/
def PowGrowth (fp0 : List (FnNode B)) (P j : ℕ) (q : List (FnNode B) × Option ℕ) : Prop :=
  ∃ e, q.1 = fp0 ++ e ∧ e.length ≤ 2 * j ∧
    (∀ z ∈ e, ∃ a c, z = .comp a c ∧ a ≤ P + 2 * j ∧ c ≤ P + 2 * j) ∧ ∀ p ∈ q.2, p ≤ P + 2 * j

/-- The power growth invariant holds at the start. -/
theorem powGrowth_start (fp0 : List (FnNode B)) {P : ℕ} {o : Option ℕ} (ho : ∀ p ∈ o, p ≤ P) :
    PowGrowth fp0 P 0 (fp0, o) :=
  ⟨[], by simp, by simp, by simp, fun p hp => by simpa using ho p hp⟩

/-- One bit step of the power construction keeps the function program within the growth bound. -/
theorem powGrowth_step {fp0 : List (FnNode B)} {P x j : ℕ} (hP : fp0.length ≤ P) (hx : x ≤ P)
    {q : List (FnNode B) × Option ℕ} (h : PowGrowth fp0 P j q) (bit : Bool) :
    PowGrowth fp0 P (j + 1) (fpPowBit x q bit) := by
  obtain ⟨l, o⟩ := q
  obtain ⟨e, he, hel, hnodes, ho⟩ := h
  simp only at he ho
  subst he
  have hmono : ∀ z ∈ e, ∃ a c, z = FnNode.comp a c ∧ a ≤ P + 2 * (j + 1) ∧ c ≤ P + 2 * (j + 1) := fun z hz => by
    obtain ⟨a, c, rfl, ha, hc⟩ := hnodes z hz
    exact ⟨a, c, rfl, by omega, by omega⟩
  cases o with
  | none =>
      cases bit
      · exact ⟨e, rfl, by omega, hmono, fun p hp => by simp [fpPowBit] at hp⟩
      · refine ⟨e, rfl, by omega, hmono, fun p hp => ?_⟩
        simp only [fpPowBit, ↓reduceIte, fpMulR, Option.mem_def, Option.some.injEq] at hp
        omega
  | some p =>
      have hp := ho p rfl
      cases bit
      · refine ⟨e ++ [.comp p p], by simp [fpPowBit], by simp; omega, fun z hz => ?_, fun p' hp' => ?_⟩
        · rcases List.mem_append.mp hz with hz | hz
          · exact hmono z hz
          · rw [List.mem_singleton] at hz
            exact ⟨p, p, hz, by omega, by omega⟩
        · simp only [fpPowBit, Bool.false_eq_true, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp'
          simp only [List.length_append] at hp'
          omega
      · refine ⟨e ++ [.comp p p, .comp x (fp0 ++ e).length], by simp [fpPowBit, fpMulR], by simp; omega,
          fun z hz => ?_, fun p' hp' => ?_⟩
        · rcases List.mem_append.mp hz with hz | hz
          · exact hmono z hz
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · exact ⟨p, p, rfl, by omega, by omega⟩
            · exact ⟨x, (fp0 ++ e).length, rfl, by omega, by simp; omega⟩
        · simp only [fpPowBit, ↓reduceIte, fpMulR, Option.mem_def, Option.some.injEq] at hp'
          simp only [List.length_append, List.length_singleton] at hp'
          omega

/-- The power growth invariant is preserved along the bits of the exponent. -/
theorem foldl_powGrowth {fp0 : List (FnNode B)} {P x : ℕ} (hP : fp0.length ≤ P) (hx : x ≤ P) :
    ∀ (bs : List Bool) (j : ℕ) (q : List (FnNode B) × Option ℕ),
      PowGrowth fp0 P j q → PowGrowth fp0 P (j + bs.length) (bs.foldl (fpPowBit x) q)
  | [], j, q, h => by simpa using h
  | b :: bs, j, q, h => by
      rw [List.foldl_cons, List.length_cons, show j + (bs.length + 1) = (j + 1) + bs.length by omega]
      exact foldl_powGrowth hP hx bs (j + 1) _ (powGrowth_step hP hx h b)

/-- The second component of the decorated geometric fold over the bits `bs` is the power-bit fold
    of `bs` over the second component of the starting state. -/
theorem foldl_geoBitD_snd (t y : ℕ) (desc : Bool) : ∀ (bs : List Bool)
    (q : (DecoProgram × ℕ) × (List (FnNode B) × Option ℕ)),
    (bs.foldl (geoBitD t y desc) q).2 = bs.foldl (fpPowBit t) q.2
  | [], _ => rfl
  | b :: bs, q => by
      rw [List.foldl_cons, List.foldl_cons, foldl_geoBitD_snd t y desc bs]
      rfl

/-- **The blocks of powers by doubling**: `b` bits write at most `4 b` nodes and raise the depth bound by `4 b`, the
power below the bound of its facts. -/
theorem foldl_geoBitD_props (t y : ℕ) (desc : Bool) {m : ℕ} (hy : natBitEncoding.size y ≤ m)
    (ht : natBitEncoding.size t ≤ m) {fp0 : List (FnNode B)} {P : ℕ} (hP : fp0.length ≤ P) (htP : t ≤ P) :
    ∀ (bs : List Bool) (q : (DecoProgram × ℕ) × (List (FnNode B) × Option ℕ)) (H j : ℕ), DepthLE q.1.1 H →
      FOK m q.1.1 → natBitEncoding.size q.1.2 ≤ m → PowGrowth fp0 P j q.2 →
      natBitEncoding.size (P + 2 * (j + bs.length)) ≤ m → q.1.1.length + 4 * bs.length + 4 ≤ m →
      (∃ extra, (bs.foldl (geoBitD t y desc) q).1.1 = q.1.1 ++ extra) ∧
        (bs.foldl (geoBitD t y desc) q).1.1.length ≤ q.1.1.length + 4 * bs.length ∧
        DepthLE (bs.foldl (geoBitD t y desc) q).1.1 (H + 4 * bs.length) ∧ FOK m (bs.foldl (geoBitD t y desc) q).1.1 ∧
        natBitEncoding.size (bs.foldl (geoBitD t y desc) q).1.2 ≤ m
  | [], q, H, _, hH, hF, hq, _, _, _ => ⟨⟨[], by simp⟩, by simp, by simpa using hH, hF, hq⟩
  | b :: bs, q, H, j, hH, hF, hq, hinv, hP2, hm => by
      simp only [List.length_cons] at hP2 hm
      have hp : ∀ p ∈ q.2.2, natBitEncoding.size p ≤ m := fun p hp' => by
        obtain ⟨-, -, -, -, ho⟩ := hinv
        exact (natBitEncoding_size_mono (by have := ho p hp'; omega)).trans hP2
      obtain ⟨⟨e1, he1⟩, l1, d1, f1, s1⟩ := geoBitD_props t y desc q b hH hF (by omega) hq hy ht hp
      obtain ⟨⟨e2, he2⟩, l2, d2, f2, s2⟩ := foldl_geoBitD_props t y desc hy ht hP htP bs (geoBitD t y desc q b)
        (H + 4) (j + 1) d1 f1 s1 (by rw [geoBitD_fp]; exact powGrowth_step hP htP hinv b)
        (by rw [show j + 1 + bs.length = j + (bs.length + 1) by omega]; exact hP2) (by omega)
      rw [List.foldl_cons]
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, ?_, d2.mono ?_, f2, s2⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega

/-- **The blocks `t^j y` for `j < k`**: at most `4 b + 1` nodes, the depth bound raised by `4 b + 1`, `b` the bits of
`k`, and the function program grown by the composite nodes of the power. -/
theorem geoWordD_props (ps : DecoProgram) (fp : List (FnNode B)) (t y k : ℕ) (desc : Bool) {H m : ℕ}
    (hH : DepthLE ps H) (hF : FOK m ps) (hy : natBitEncoding.size y ≤ m) (ht : natBitEncoding.size t ≤ m)
    (hP : natBitEncoding.size (fp.length + t + 2 * k.bits.length) ≤ m) (hm : ps.length + 4 * k.bits.length + 5 ≤ m) :
    (∃ extra, (geoWordD ps fp t y k desc).1.1 = ps ++ extra) ∧
      (geoWordD ps fp t y k desc).1.1.length ≤ ps.length + 4 * k.bits.length + 1 ∧
      DepthLE (geoWordD ps fp t y k desc).1.1 (H + 4 * k.bits.length) ∧ FOK m (geoWordD ps fp t y k desc).1.1 ∧
      natBitEncoding.size (geoWordD ps fp t y k desc).1.2 ≤ m ∧
      PowGrowth fp (fp.length + t) k.bits.length (geoWordD ps fp t y k desc).2 := by
  obtain ⟨p1, p2, -, p4, p5⟩ := push_props_leaf hH hF (Or.inl rfl) (nodeOK_empty m) (by omega)
  have h0 : PowGrowth fp (fp.length + t) 0 (fp, none) := powGrowth_start fp (fun p hp => absurd hp (by simp))
  obtain ⟨⟨e, he⟩, l1, d1, f1, s1⟩ := foldl_geoBitD_props t y desc hy ht (fp0 := fp) (P := fp.length + t)
    (by omega) (by omega) k.bits.reverse (push ps .empty, (fp, none)) H 0 p2 p4 p5 h0
    (by rw [List.length_reverse, Nat.zero_add]; exact hP) (by rw [List.length_reverse]; simp only at p1 ⊢; omega)
  have hinv := foldl_powGrowth (P := fp.length + t) (x := t) (by omega) (by omega) k.bits.reverse 0 (fp, none) h0
  rw [List.length_reverse, Nat.zero_add] at hinv
  rw [List.length_reverse] at l1 d1
  unfold geoWordD
  refine ⟨⟨[.empty] ++ e, by rw [he, push, List.append_assoc]⟩, by simp only at p1 l1 ⊢; omega, d1, f1, s1, ?_⟩
  rw [foldl_geoBitD_snd]
  exact hinv

/-! ## Records -/

/-- The bounds of the numbers of a record on addresses: the bits of the widths, the counts and the numbers of slices
at most `E`, the other numbers at most `R` bits. -/
def RecBitsOKF (R E : ℕ) : CRecord ℕ → Prop
  | .iso w _ f => w.bits.length ≤ E ∧ natBitEncoding.size f ≤ R
  | .move l s _ f => natBitEncoding.size l ≤ R ∧ natBitEncoding.size s ≤ R ∧ natBitEncoding.size f ≤ R
  | .batch k t sl _ => k.bits.length ≤ E ∧ sl.length ≤ E ∧ natBitEncoding.size t ≤ R ∧
      (∀ x ∈ sl, natBitEncoding.size x.1 ≤ R ∧ natBitEncoding.size x.2.1 ≤ R ∧ natBitEncoding.size x.2.2.2 ≤ R) ∧
      natBitEncoding.size (sl.map fun x => x.2.1).sum ≤ R

/-- The nodes written by a record on addresses, uniformly. -/
def valNodesD (H E : ℕ) : ℕ := E * (2 * (H + 3 * E) + 5) + 2 * H + 4 * E + 6

/-- The growth of the depth bound at a record on addresses, uniformly. -/
def valDepthD (E : ℕ) : ℕ := 7 * E + 3

/-- **A record on addresses writes at most `valNodesD H E` nodes and raises the depth bound by `valDepthD E`**; the
function program grows by at most `2 E` composite nodes with numbers of at most `m` bits. -/
theorem valRecFD_props (st : ValStD B) (x : CRecord ℕ) {H m R E : ℕ} (hH : DepthLE st.1 H) (hF : FOK m st.1)
    (hr : natBitEncoding.size st.2.1 ≤ m) (hx : RecBitsOKF R E x) (hR : R ≤ m)
    (hL : natBitEncoding.size (st.2.2.length + 2 * E) + R + 1 ≤ m)
    (hm : st.1.length + valNodesD H E + 2 * (H + valDepthD E) + 8 ≤ m) :
    (valRecFD st x).1.length ≤ st.1.length + valNodesD H E ∧ DepthLE (valRecFD st x).1 (H + valDepthD E) ∧
      FOK m (valRecFD st x).1 ∧ natBitEncoding.size (valRecFD st x).2.1 ≤ m ∧
      ∃ e, (valRecFD st x).2.2 = st.2.2 ++ e ∧ e.length ≤ 2 * E ∧
        ∀ z ∈ e, ∃ a c, z = .comp a c ∧ natBitEncoding.size a ≤ m ∧ natBitEncoding.size c ≤ m := by
  obtain ⟨ps, root, fp⟩ := st
  simp only at hH hF hr hL hm ⊢
  unfold valNodesD valDepthD at hm ⊢
  cases x with
  | iso w ρ f =>
      obtain ⟨hw, hf⟩ := hx
      obtain ⟨-, l1, d1, f1, s1⟩ := isoD_props ps root w f hH hF (by omega) hr (by omega)
      exact ⟨by simp only [valRecFD]; omega, by simp only [valRecFD]; exact d1.mono (by omega), f1, s1, [],
        by simp [valRecFD], by simp, by simp⟩
  | move l s ρ f =>
      obtain ⟨hl, hs, hf⟩ := hx
      obtain ⟨-, l1, d1, f1, s1⟩ := moveD_props ps root l s ρ f hH hF (by omega) hr (by omega) (by omega)
        (by omega)
      exact ⟨by simp only [valRecFD]; omega, by simp only [valRecFD]; exact d1.mono (by omega), f1, s1, [],
        by simp [valRecFD], by simp, by simp⟩
  | batch k t sl img =>
      obtain ⟨hk, hsl, ht, hxs, hsum⟩ := hx
      have hmul : sl.length * (2 * (H + 3 * sl.length) + 5) ≤ E * (2 * (H + 3 * E) + 5) :=
        Nat.mul_le_mul hsl (by omega)
      obtain ⟨-, l1, d1, f1, s1⟩ := batchBaseD_props ps root t sl img hH hF hr (by omega)
        (fun x hx => ⟨(hxs x hx).1.trans hR, (hxs x hx).2.1.trans hR, (hxs x hx).2.2.trans hR⟩) (hsum.trans hR)
        (by omega) (by omega)
      have hP : natBitEncoding.size (fp.length + t + 2 * k.bits.length) ≤ m := by
        have h1 := natBitEncoding_size_mono (show fp.length + t + 2 * k.bits.length ≤ fp.length + 2 * E + t by omega)
        have h2 := natBitEncoding_size_add_le (fp.length + 2 * E) t
        omega
      obtain ⟨-, l2, d2, f2, s2, ⟨e, he, hel, hnodes, -⟩⟩ := geoWordD_props (batchBaseD ps root t sl img).1 fp t
        (batchBaseD ps root t sl img).2 k (!img) d1 f1 s1 (by omega) hP (by omega)
      obtain ⟨c1, c2, -, c4, c5⟩ := push_props_cat d2 f2 root _ hr s2 (by omega)
      refine ⟨?_, ?_, c4, c5, e, he, by omega, fun z hz => ?_⟩
      · simp only [valRecFD]
        omega
      · simp only [valRecFD]
        exact c2.mono (by omega)
      · obtain ⟨a, c, rfl, ha, hc⟩ := hnodes z hz
        exact ⟨a, c, rfl, (natBitEncoding_size_mono ha).trans hP, (natBitEncoding_size_mono hc).trans hP⟩

/-- The decorated value node bound is monotone in the height. -/
theorem valNodesD_mono {H H' E : ℕ} (hH : H ≤ H') : valNodesD H E ≤ valNodesD H' E := by
  unfold valNodesD
  have : E * (2 * (H + 3 * E) + 5) ≤ E * (2 * (H' + 3 * E) + 5) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The records on addresses**: `r` records write at most `r · valNodesD H' E` nodes and raise the depth bound by
`r · valDepthD E`, `H'` the final depth bound; the function program grows by at most `2 E r` composite nodes. -/
theorem foldl_valRecFD_props (R E : ℕ) {m : ℕ} (hR : R ≤ m) : ∀ (rs : List (CRecord ℕ)) (st : ValStD B) (H : ℕ),
    DepthLE st.1 H → FOK m st.1 → natBitEncoding.size st.2.1 ≤ m → (∀ x ∈ rs, RecBitsOKF R E x) →
    natBitEncoding.size (st.2.2.length + 2 * E * (rs.length + 1)) + R + 1 ≤ m →
    st.1.length + rs.length * valNodesD (H + rs.length * valDepthD E) E +
      2 * (H + (rs.length + 1) * valDepthD E) + 8 ≤ m →
    (rs.foldl valRecFD st).1.length ≤ st.1.length + rs.length * valNodesD (H + rs.length * valDepthD E) E ∧
      DepthLE (rs.foldl valRecFD st).1 (H + rs.length * valDepthD E) ∧ FOK m (rs.foldl valRecFD st).1 ∧
      natBitEncoding.size (rs.foldl valRecFD st).2.1 ≤ m ∧
      ∃ e, (rs.foldl valRecFD st).2.2 = st.2.2 ++ e ∧ e.length ≤ 2 * E * rs.length ∧
        ∀ z ∈ e, ∃ a c, z = .comp a c ∧ natBitEncoding.size a ≤ m ∧ natBitEncoding.size c ≤ m
  | [], st, H, hH, hF, hr, _, _, _ => ⟨by simp, by simpa using hH, hF, hr, [], by simp, by simp, by simp⟩
  | x :: rs, st, H, hH, hF, hr, hx, hL, hm => by
      simp only [List.length_cons] at hL hm
      have hmono : valNodesD H E ≤ valNodesD (H + (rs.length + 1) * valDepthD E) E := valNodesD_mono (by omega)
      have hmul : (rs.length + 1) * valNodesD (H + (rs.length + 1) * valDepthD E) E =
          rs.length * valNodesD (H + (rs.length + 1) * valDepthD E) E +
            valNodesD (H + (rs.length + 1) * valDepthD E) E := by ring
      have hmulD : (rs.length + 1 + 1) * valDepthD E = (rs.length + 1) * valDepthD E + valDepthD E := by ring
      have hD1 : valDepthD E ≤ (rs.length + 1) * valDepthD E := Nat.le_mul_of_pos_left _ (by omega)
      have hE2 : 2 * E * (rs.length + 1 + 1) = 2 * E * (rs.length + 1) + 2 * E := by ring
      have hE1 : 2 * E ≤ 2 * E * (rs.length + 1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have hL1 : natBitEncoding.size (st.2.2.length + 2 * E) + R + 1 ≤ m :=
        le_trans (by have := natBitEncoding_size_mono (show st.2.2.length + 2 * E ≤
          st.2.2.length + 2 * E * (rs.length + 1 + 1) by omega); omega) hL
      obtain ⟨l1, d1, f1, s1, e1, he1, hel1, hn1⟩ := valRecFD_props st x hH hF hr (hx x List.mem_cons_self) hR hL1
        (by omega)
      have hHH : H + valDepthD E + rs.length * valDepthD E = H + (rs.length + 1) * valDepthD E := by ring
      have hHH2 : H + valDepthD E + (rs.length + 1) * valDepthD E = H + (rs.length + 1 + 1) * valDepthD E := by
        ring
      have hL2 : natBitEncoding.size ((valRecFD st x).2.2.length + 2 * E * (rs.length + 1)) + R + 1 ≤ m := by
        rw [he1, List.length_append]
        exact le_trans (by have := natBitEncoding_size_mono (show st.2.2.length + e1.length + 2 * E * (rs.length + 1)
          ≤ st.2.2.length + 2 * E * (rs.length + 1 + 1) by omega); omega) hL
      have hm1 : (valRecFD st x).1.length + rs.length * valNodesD (H + valDepthD E + rs.length * valDepthD E) E +
          2 * (H + valDepthD E + (rs.length + 1) * valDepthD E) + 8 ≤ m := by
        rw [hHH, hHH2]
        omega
      obtain ⟨g1, g2, g3, g4, e2, he2, hel2, hn2⟩ := foldl_valRecFD_props R E hR rs (valRecFD st x) (H + valDepthD E)
        d1 f1 s1 (fun y hy => hx y (List.mem_cons_of_mem x hy)) hL2 hm1
      rw [hHH] at g1 g2
      rw [List.foldl_cons]
      simp only [List.length_cons]
      refine ⟨by omega, g2, g3, g4, e1 ++ e2, by rw [he2, he1, List.append_assoc], ?_, fun z hz => ?_⟩
      · have : 2 * E * (rs.length + 1) = 2 * E * rs.length + 2 * E := by ring
        simp only [List.length_append]
        omega
      · rcases List.mem_append.mp hz with hz | hz
        · exact hn1 z hz
        · exact hn2 z hz

end SymPlGH.Algorithm.Bands
