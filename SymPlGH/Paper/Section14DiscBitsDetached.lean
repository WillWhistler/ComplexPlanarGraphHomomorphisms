module

public import SymPlGH.Paper.Section14DiscBitsComp
public import SymPlGH.Paper.Section14DiscBitsClose
public import SymPlGH.Paper.Section14DiscLinkedRot
public import SymPlGH.Paper.Section14CompositeCupBlocksWord
public import SymPlGH.Paper.Section14RecordPlusCloseMain
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths

/-!
# The marked wires of the detached trees (Section 14.10, Lemma 14.55)

The disc of a detached tree (`detachedDisc`) marks wires as the expansion of the tree (`PlusCatalogue.treeMap`) does:
the local tensors of the tree are unmarked, a string crossing the branch is wrapped round the disc of its subtree
block by block (`crossWraps`), its crossings `chiTerm` passing the marking of the string over the three colour wires of
the port unmarked, and the old crossing puts the cup of the string and lets the colour pass it. An equality tensor sends
its three unmarked colour wires to six (`eqDisc`), the further subtrees then the first, as `forestMap` does.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)


theorem termBits_tensor_nil' {f : Term Letter (Piece P)} {bs bt : List Bool} {act : Bool}
    (h : termBits Cat ws (.tensor f (.ident [])) bs bt act) : termBits Cat ws f bs bt act := by
  obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h₁, ⟨rfl, h2, rfl⟩, rfl⟩ := h
  rw [List.length_eq_zero_iff.mp h2]
  simpa using h₁

/-! ## Leaves -/

theorem bitRel_identity_any {q : ℕ × Bool} {v : List Bool}
    (hv : v.length = (portWordAt (Cat.plusProgram ws) q).length) :
    BitRel (S := P.R.signature) (Cat.plusProgram ws) (.identity q) v v (v.any id) := ⟨rfl, hv, by simp⟩

theorem bitRel_cup_any {q : ℕ × Bool} {v : List Bool} (hv : v.length = (portWordAt (Cat.plusProgram ws) q).length) :
    BitRel (S := P.R.signature) (Cat.plusProgram ws) (.cup q) [] (v ++ v.reverse) (v.any id) :=
  ⟨rfl, ⟨v, hv, rfl⟩, by simp⟩

theorem length_colourPort (s c : Bool) : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s c)).length = 1 := by
  rw [word_colourPort]; rfl

theorem length_emptyAddr : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).length = 0 := by
  rw [portWordAt_emptyAddr]; rfl

/-! ## The crossings of the old expansion -/

/-- **The colour passing one port from its left**, `A Y → Y A`. -/
theorem bitRel_crossRight_one (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {bs bt : List Bool} {a : Bool} :
    BitRel (Cat.plusProgram ws) (Cat.crossRight ws s c [p]) bs bt a ↔
      ∃ b : List Bool, b.length = (portWordAt (Cat.plusProgram ws) p).length ∧ bs = false :: b ∧
        bt = b ++ [false] ∧ a = b.any id := by
  have hcol := length_colourPort Cat ws s c
  have hemp := length_emptyAddr Cat ws
  constructor
  · rintro ⟨m, a₁, a₂, ⟨x₁, x₂, y₁, y₂, a₃, a₄, rfl, rfl, hc, ⟨rfl, hl, rfl⟩, rfl⟩,
      ⟨z₁, z₂, w₁, w₂, a₅, a₆, hm, rfl, ⟨rfl, hz1, rfl⟩, ⟨rfl, hz2, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨b, hb, rfl, rfl, rfl⟩ := (bitRel_crossPinv s c hp).1 hc
    rw [hemp] at hl
    rw [List.length_eq_zero_iff.mp hl] at hm ⊢
    rw [List.append_nil] at hm
    obtain ⟨rfl, rfl⟩ := List.append_inj hm (by rw [hb, hz1])
    exact ⟨b, hb, by simp, rfl, by simp⟩
  · rintro ⟨b, hb, rfl, rfl, rfl⟩
    refine ⟨b ++ [false], _, _, ⟨false :: b, [], b ++ [false], [], _, _, by simp, by simp,
      (bitRel_crossPinv s c hp).2 ⟨b, hb, rfl, rfl, rfl⟩, ⟨rfl, by rw [hemp]; rfl, rfl⟩, rfl⟩,
      ⟨b, [false], b, [false], _, _, rfl, rfl, ⟨rfl, hb, rfl⟩, ⟨rfl, by rw [hcol]; rfl, rfl⟩,
        rfl⟩, ?_⟩
    simp

/-- **The colour passing a string of ports from its right**, `Y A → A Y`, given in reverse order. -/
theorem bitRel_crossLeftRev (s c : Bool) : ∀ L : List (ℕ × Bool), (∀ q ∈ L, q.1 < Cat.n1 ws) →
    ∀ b : List Bool, b.length = (L.reverse.flatMap (portWordAt (Cat.plusProgram ws))).length →
      BitRel (Cat.plusProgram ws) (Cat.crossLeftRev ws s c L) (b ++ [false]) (false :: b) (b.any id)
  | [], _, b, hb => by
      simp only [List.reverse_nil, List.flatMap_nil, List.length_nil, List.length_eq_zero_iff] at hb
      subst hb
      exact ⟨rfl, by rw [length_colourPort]; rfl, by simp⟩
  | q :: rest, hL, b, hb => by
      have hq : q.1 < Cat.n1 ws := hL q (by simp)
      simp only [List.reverse_cons, List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hb
      have hemp := portWordAt_emptyAddr (Cat := Cat) (ws := ws)
      set n₁ := (rest.reverse.flatMap (portWordAt (Cat.plusProgram ws))).length
      have h1 : (b.take n₁).length = n₁ := by rw [List.length_take]; omega
      have h2 : (b.drop n₁).length = (portWordAt (Cat.plusProgram ws) q).length := by rw [List.length_drop]; omega
      have ih := bitRel_crossLeftRev s c rest (fun q' h' => hL q' (by simp [h'])) (b.take n₁) h1
      refine ⟨b.take n₁ ++ (false :: b.drop n₁), (b.take n₁).any id || (b.drop n₁).any id,
        (b.take n₁).any id || (b.drop n₁).any id,
        ⟨b.take n₁, b.drop n₁ ++ [false], b.take n₁, false :: b.drop n₁, _, _,
          by rw [← List.append_assoc, List.take_append_drop], rfl,
          bitRel_idPorts_of Cat ws hemp _ _ h1, (bitRel_crossProgram s c hq).2 ⟨_, h2, rfl, rfl, rfl⟩, rfl⟩,
        ⟨b.take n₁ ++ [false], b.drop n₁, false :: b.take n₁, b.drop n₁, _, _, by simp, by simp, ih,
          bitRel_identity_any Cat ws h2, rfl⟩, ?_⟩
      rw [Bool.or_self, ← List.any_append, List.take_append_drop]

theorem bitRel_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) (hps : ∀ q ∈ ps, q.1 < Cat.n1 ws) (b : List Bool)
    (hb : b.length = (ps.flatMap (portWordAt (Cat.plusProgram ws))).length) :
    BitRel (Cat.plusProgram ws) (Cat.crossLeft ws s c ps) (b ++ [false]) (false :: b) (b.any id) :=
  bitRel_crossLeftRev Cat ws s c ps.reverse (fun q hq => hps q (List.mem_reverse.mp hq)) b (by simpa using hb)

/-- **The colour passing one port from its right**, `Y A → A Y`. -/
theorem bitRel_crossLeft_one (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {bs bt : List Bool} {a : Bool}
    (h : BitRel (Cat.plusProgram ws) (Cat.crossLeft ws s c [p]) bs bt a) :
    ∃ b : List Bool, b.length = (portWordAt (Cat.plusProgram ws) p).length ∧ bs = b ++ [false] ∧
      bt = false :: b ∧ a = b.any id := by
  have hcol := length_colourPort Cat ws s c
  have hemp := length_emptyAddr Cat ws
  obtain ⟨m, a₁, a₂, ⟨x₁, x₂, y₁, y₂, a₃, a₄, rfl, rfl, ⟨rfl, hl, rfl⟩, hc, rfl⟩,
    ⟨z₁, z₂, w₁, w₂, a₅, a₆, hm, rfl, ⟨rfl, hz1, rfl⟩, ⟨rfl, hz2, rfl⟩, rfl⟩, rfl⟩ := h
  obtain ⟨b, hb, rfl, rfl, rfl⟩ := (bitRel_crossProgram s c hp).1 hc
  rw [hemp, List.length_eq_zero_iff] at hl
  subst hl
  rw [hcol] at hz1
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hz1
  simp only [List.nil_append, List.cons_append, List.cons.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact ⟨b, hb, by simp, rfl, by simp⟩

/-- **The dual colour passing one port from its left**, `A^∨ Y → Y A^∨`, marks only the port, the colour bent round
it unmarked. -/
theorem bitRel_crossDual_one (s : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {bs bt : List Bool} {a : Bool}
    (h : BitRel (Cat.plusProgram ws) (crossDualExpr Cat ws s [p]) bs bt a) :
    ∃ b : List Bool, b.length = (portWordAt (Cat.plusProgram ws) p).length ∧ bs = false :: b ∧
      bt = b ++ [false] ∧ a = b.any id := by
  have hct := length_colourPort Cat ws s true
  have hcf := length_colourPort Cat ws s false
  obtain ⟨m₁, a₁, a₂, h1, h23, rfl⟩ := h
  obtain ⟨x, yz, _, _, _, _, rfl, rfl, ⟨rfl, hx, rfl⟩, hyz, rfl⟩ := h1
  obtain ⟨y, z, _, _, _, _, rfl, rfl, ⟨rfl, hy, rfl⟩, ⟨rfl, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩ := hyz
  rw [hct] at hx
  rw [hcf] at hg
  obtain ⟨x₀, rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨g₀, rfl⟩ := List.length_eq_one_iff.mp hg
  obtain ⟨m₂, a₃, a₄, h2, h3, rfl⟩ := h23
  obtain ⟨u₁, u₂₃, _, _, _, _, hm1, rfl, ⟨rfl, hu1, rfl⟩, h2', rfl⟩ := h2
  obtain ⟨u₂, u₃, _, _, _, _, rfl, rfl, hcl, ⟨rfl, hu3, rfl⟩, rfl⟩ := h2'
  obtain ⟨b, hb, rfl, rfl, rfl⟩ := bitRel_crossLeft_one Cat ws s false hp hcl
  rw [hct] at hu1 hu3
  obtain ⟨u₁₀, rfl⟩ := List.length_eq_one_iff.mp hu1
  obtain ⟨u₃₀, rfl⟩ := List.length_eq_one_iff.mp hu3
  simp only [List.singleton_append, List.cons.injEq, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.append_assoc] at hm1
  obtain ⟨rfl, hm1⟩ := hm1
  obtain ⟨hyb, hm1'⟩ := List.append_inj' hm1 rfl
  simp only [List.cons.injEq, and_true] at hm1'
  obtain ⟨rfl, rfl⟩ := hm1'
  subst hyb
  obtain ⟨c₁, c₂₃, _, _, _, _, hm2, rfl, ⟨rfl, ⟨w, hw, rfl⟩, rfl⟩, h3', rfl⟩ := h3
  obtain ⟨e₁, e₂, _, _, _, _, rfl, rfl, ⟨rfl, he1, rfl⟩, ⟨rfl, he2, rfl⟩, rfl⟩ := h3'
  rw [hcf] at hw
  rw [hct] at he2
  obtain ⟨w₀, rfl⟩ := List.length_eq_one_iff.mp hw
  obtain ⟨e₂₀, rfl⟩ := List.length_eq_one_iff.mp he2
  simp only [List.singleton_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq] at hm2
  obtain ⟨rfl, rfl, hm2⟩ := hm2
  obtain ⟨hm2a, hm2'⟩ := List.append_inj' hm2 rfl
  simp only [List.cons.injEq, and_true] at hm2'
  subst hm2' hm2a
  exact ⟨_, hy, by simp, by simp, by simp⟩

/-! ## The crossings of a wrap of the disc of a subtree -/

theorem list_two {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem list_three {α : Type} {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

/-- **The crossings of a string with the port `A^∨ A A`** pass the marking of the string over the three colour wires,
which are unmarked. -/
theorem termBits_chiTerm (s : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (chiTerm Cat ws s [p]) bs bt a) :
    ∃ u : List Bool, u.length = (portWordAt (Cat.plusProgram ws) p).length ∧ bs = [false, false, false] ++ u ∧
      bt = u ++ [false, false, false] ∧ a = u.any id := by
  obtain ⟨m₁, a₁, a₂₃, h1, h23, rfl⟩ := h
  obtain ⟨x, y, _, y', _, _, rfl, rfl, ⟨rfl, hx, rfl⟩, hy, rfl⟩ := h1
  rw [termBits_atom_of (by simp [crossPiece])] at hy
  obtain ⟨b, hb, rfl, rfl, rfl⟩ := (bitRel_crossRight_one Cat ws s false hp).1 hy
  obtain ⟨m₂, a₂, a₃, h2, h3, rfl⟩ := h23
  obtain ⟨x₁, yz, _, _, _, _, hm1, rfl, ⟨rfl, hx1, rfl⟩, h2', rfl⟩ := h2
  obtain ⟨y₁, z₁, _, _, _, _, rfl, rfl, hy1, ⟨rfl, hz1, rfl⟩, rfl⟩ := h2'
  rw [termBits_atom_of (by simp [crossPiece])] at hy1
  obtain ⟨b', hb', rfl, rfl, rfl⟩ := (bitRel_crossRight_one Cat ws s false hp).1 hy1
  simp only [List.length_cons, List.length_nil] at hx hx1 hz1
  obtain ⟨x₀, rfl⟩ := List.length_eq_one_iff.mp hx1
  obtain ⟨z₀, rfl⟩ := List.length_eq_one_iff.mp hz1
  obtain ⟨xa, xb, rfl⟩ := list_two (by simpa using hx)
  simp only [List.cons_append, List.nil_append, List.cons.injEq, List.singleton_append] at hm1
  obtain ⟨rfl, rfl, hm1⟩ := hm1
  obtain ⟨-, hm1'⟩ := List.append_inj' hm1 rfl
  simp only [List.cons.injEq, and_true] at hm1'
  subst hm1'
  obtain ⟨c, d, _, d', _, _, hm2, rfl, hc, ⟨rfl, hd, rfl⟩, rfl⟩ := h3
  rw [termBits_atom_of (by simp [crossDualPiece])] at hc
  obtain ⟨b'', hb'', rfl, rfl, rfl⟩ := bitRel_crossDual_one Cat ws s hp hc
  simp only [List.length_cons, List.length_nil] at hd
  obtain ⟨da, db, rfl⟩ := list_two (by simpa using hd)
  simp only [List.cons_append, List.singleton_append, List.nil_append, List.cons.injEq, List.append_assoc] at hm2
  obtain ⟨rfl, hm2⟩ := hm2
  obtain ⟨hm2a, hm2'⟩ := List.append_inj' hm2 (by simp)
  simp only [List.cons.injEq, and_true] at hm2'
  obtain ⟨rfl, rfl⟩ := hm2'
  subst hm2a
  obtain rfl : b = b' := List.append_cancel_right hm1
  exact ⟨_, hb', by simp, by simp, by simp⟩

/-- The string of a node of the program, or of its dual, is the word of its flattened port. -/
theorem portWordAt_flatAddr {q : ℕ} (hq : q < ws.length) (b : Bool) :
    portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws q, b) = oflat Cat ws q b := by
  cases b <;> simp [portWordAt, oflat, Cat.word_flatAddr ws q hq, PlusCatalogue.flatW]

theorem oflat_eq_flatW (q : ℕ) (b : Bool) : oflat Cat ws q b = Cat.flatW (Item.word ws (.node q b)) := by
  cases b <;> simp [oflat, Item.word, PlusCatalogue.flatW, Cat.flatMap_wl_dualWord]

/-- **The blocks of the string of a node spell its string**, in letters of the datum. -/
theorem sum_refsCut (hB : Backward ws) (f q : ℕ) (b : Bool) (cuts : List ℕ) (hq : q < ws.length) :
    ((refsCut Cat ws f q b cuts).map fun r => (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws r.1, r.2)).length).sum =
      (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws q, b)).length := by
  have hlt := refsCut_lt Cat ws hB f q b cuts hq
  have e1 : ((refsCut Cat ws f q b cuts).map fun r => (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws r.1, r.2)).length) =
      (refsCut Cat ws f q b cuts).map fun r => (oflat Cat ws r.1 r.2).length :=
    List.map_congr_left fun r hr => by rw [portWordAt_flatAddr Cat ws (hlt r hr)]
  rw [e1, portWordAt_flatAddr Cat ws hq, ← List.length_flatMap, oflat_eq_flatW]
  have e2 : (refsCut Cat ws f q b cuts).flatMap (fun r => oflat Cat ws r.1 r.2) =
      Cat.flatW ((refsCut Cat ws f q b cuts).flatMap fun r => Item.word ws (.node r.1 r.2)) := by
    simp only [oflat_eq_flatW, PlusCatalogue.flatW, List.flatMap_assoc]
  rw [e2, refsCut_spellW hB f q b cuts hq]

/-- **A wrap of the disc of a subtree by a block of a string crossing the branch**: the colour wires of its port are
unmarked, and the marking of the block and its reverse stand round that of the disc inside. -/
theorem termBits_crossWrap (hL : Cat.WordsListed ws) (s : Bool) {r : ℕ × Bool} (hr : r.1 < ws.length)
    {D : Disc Letter (Piece P)} {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (Disc.term (plusKinds Cat ws) (crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] D)) bs bt a) :
    bs = [false, false, false] ∧ ∃ u t aD, u.length = (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws r.1, r.2)).length ∧
      termBits Cat ws (Disc.term (plusKinds Cat ws) D) [false, false, false] t aD ∧ bt = u ++ (t ++ u.reverse) ∧
      (a = true → (aD || u.any id) = true) := by
  have hp1 := flatAddr_lt_n1_of Cat ws hr
  have hX : Cat.Listed (Cat.pws ws [(Cat.flatAddr ws r.1, r.2)]) := listed_pws Cat ws hL _
  have hXl : (Cat.pws ws [(Cat.flatAddr ws r.1, r.2)]).length =
      (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws r.1, r.2)).length := by
    simp [PlusCatalogue.pws]
  simp only [crossWrap, Disc.term] at h
  obtain ⟨m₁, a₁, a₂₃, h1, h23, rfl⟩ := h
  obtain ⟨x, y, _, _, _, _, rfl, rfl, ⟨rfl, hx, rfl⟩, hy, rfl⟩ := h1
  obtain ⟨rfl, u, hu, rfl, rfl⟩ := termBits_cup Cat ws hX hy
  obtain ⟨m₂, a₂, a₃, h2, h3, rfl⟩ := h23
  obtain ⟨c, d, c', _, _, _, hm1, rfl, hchi, ⟨rfl, hd, rfl⟩, rfl⟩ := h2
  rw [length_dualStr_plus] at hd
  rw [← List.append_assoc] at hm1
  obtain ⟨hc, rfl⟩ := List.append_inj' hm1 (by rw [hd, List.length_reverse, hu])
  subst hc
  obtain ⟨u₀, hu₀, he, rfl, rfl⟩ := termBits_chiTerm Cat ws s hp1 hchi
  simp only [detPort, List.length_cons, List.length_nil] at hx
  obtain ⟨hx3, rfl⟩ := List.append_inj he (by simpa using hx)
  subst hx3
  obtain ⟨_, fg, e, _, _, _, hm2, rfl, ⟨rfl, he', rfl⟩, h3', rfl⟩ := h3
  obtain ⟨g₁, _, _, g₂, _, _, rfl, rfl, hD, ⟨rfl, hg2, rfl⟩, rfl⟩ := h3'
  rw [length_dualStr_plus] at hg2
  obtain ⟨rfl, hm2'⟩ := List.append_inj (show u ++ ([false, false, false] ++ u.reverse) = e ++ (g₁ ++ g₂) by
    rw [← hm2]; simp) (by rw [he', hu])
  obtain ⟨rfl, rfl⟩ := List.append_inj' hm2' (by rw [hg2, List.length_reverse, hu])
  refine ⟨rfl, u, _, _, by rw [hu, hXl], hD, rfl, fun ha => ?_⟩
  simp only [Bool.or_eq_true_iff, List.any_append, List.any_reverse, Bool.or_self, List.any_cons, List.any_nil,
    id, Bool.or_false] at ha ⊢
  tauto

/-- **The wraps of the disc of a subtree by the blocks of a string**: the marking of the blocks, a list and its
reverse, round that of the disc inside, whose colour wires are unmarked. -/
theorem termBits_crossWraps (hL : Cat.WordsListed ws) (s : Bool) (D : Disc Letter (Piece P)) :
    ∀ (rs : List (ℕ × Bool)), (∀ r ∈ rs, r.1 < ws.length) → ∀ {zs bt : List Bool} {a : Bool},
      (∀ z ∈ zs, z = false) →
      termBits Cat ws (Disc.term (plusKinds Cat ws) (crossWraps Cat ws s rs D)) zs bt a →
      ∃ U t aD zs', (∀ z ∈ zs', z = false) ∧
        U.length = (rs.map fun r => (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws r.1, r.2)).length).sum ∧
        termBits Cat ws (Disc.term (plusKinds Cat ws) D) zs' t aD ∧ bt = U ++ (t ++ U.reverse) ∧
        (a = true → (aD || U.any id) = true)
  | [], _, zs, bt, a, hz, h => ⟨[], bt, a, zs, hz, rfl, h, by simp, fun ha => by simp [ha]⟩
  | r :: rs, hr, zs, bt, a, hz, h => by
      simp only [crossWraps, List.foldr_cons] at h
      obtain ⟨rfl, u, t, aD, hu, hD, rfl, ia⟩ := termBits_crossWrap Cat ws hL s (hr r (by simp)) h
      obtain ⟨U, t', aD', zs', hz', hU, hD', rfl, ia'⟩ := termBits_crossWraps hL s D rs
        (fun r' h' => hr r' (by simp [h'])) (by simp) hD
      refine ⟨u ++ U, t', aD', zs', hz', by simp [hu, hU], hD', by simp, fun ha => ?_⟩
      have := ia ha
      simp only [Bool.or_eq_true_iff, List.any_append] at this ⊢
      rcases this with h' | h'
      · rcases Bool.or_eq_true_iff.mp (ia' h') with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Or.inr h'')
      · exact Or.inr (Or.inl h')

/-! ## The crossings of the old expansion of a tree -/

/-- **A crossing of the old expansion of a tree**: the cup of the string `Y`, the colour passing `Y` from its left,
then the map of the subtree between `Y` and `Y^∨`. -/
theorem bitRel_oldCross (s : Bool) {Y : ℕ × Bool} (hY : Y.1 < Cat.n1 ws) {cj : CExpr P.R.signature}
    {t : List Bool} {a : Bool} (hc : BitRel (Cat.plusProgram ws) cj [false] t a) {v : List Bool}
    (hv : v.length = (portWordAt (Cat.plusProgram ws) Y).length) :
    ∃ a', BitRel (Cat.plusProgram ws)
      (.comp (.tensor (.identity (Cat.colourPort ws s false)) (.cup Y))
        (.comp (.tensor (Cat.crossRight ws s false [Y]) (.identity (Y.1, !Y.2)))
          (.tensor (.identity Y) (.tensor cj (.identity (Y.1, !Y.2)))))) [false] (v ++ (t ++ v.reverse)) a' ∧
      ((a || v.any id) = true → a' = true) := by
  have hcol := length_colourPort Cat ws s false
  have hYd : v.reverse.length = (portWordAt (Cat.plusProgram ws) (Y.1, !Y.2)).length := by
    rw [List.length_reverse, hv, portWordAt_flip_length]
  refine ⟨_, ⟨[false] ++ (v ++ v.reverse), _, _,
    ⟨[false], [], [false], v ++ v.reverse, _, _, rfl, rfl, ⟨rfl, by rw [hcol]; rfl, rfl⟩,
      bitRel_cup_any Cat ws hv, rfl⟩,
    ⟨v ++ [false] ++ v.reverse, _, _,
      ⟨false :: v, v.reverse, v ++ [false], v.reverse, _, _, by simp, rfl,
        (bitRel_crossRight_one Cat ws s false hY).2 ⟨v, hv, rfl, rfl, rfl⟩, ⟨rfl, hYd, rfl⟩, rfl⟩,
      ⟨v, [false] ++ v.reverse, v, t ++ v.reverse, _, _, by simp, rfl, ⟨rfl, hv, rfl⟩,
        ⟨[false], v.reverse, t, v.reverse, _, _, rfl, rfl, hc, ⟨rfl, hYd, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, fun ha => ?_⟩
  simp only [Bool.or_eq_true_iff] at ha
  rcases ha with ha | ha <;> simp [ha]

/-! ## The local tensors of the old expansion are unmarked -/

theorem any_false_of {l : List Bool} (h : ∀ z ∈ l, z = false) : l.any id = false :=
  List.any_eq_false.2 fun z hz => by simp [h z hz]

theorem allFalse_append {l₁ l₂ : List Bool} : (∀ z ∈ l₁ ++ l₂, z = false) ↔ (∀ z ∈ l₁, z = false) ∧ ∀ z ∈ l₂, z = false := by
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun z hz => h z (.inl hz), fun z hz => h z (.inr hz)⟩, fun h z hz => hz.elim (h.1 z) (h.2 z)⟩

theorem allFalse_replicate (n : ℕ) : ∀ z ∈ List.replicate n false, z = false := fun z hz => (List.mem_replicate.mp hz).2

/-- **The marker on a leg** is unmarked. -/
theorem bitRel_legTag (i j o : ℕ) {a : Letter} (ha : a ∈ Cat.letters) :
    BitRel (Cat.plusProgram ws) (Cat.legTag ws i j o a) [false] [false] false := by
  have h1 : (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1 := by
    simp [portWordAt, Cat.word_leafAddr ws a ha, WordNode.dualWord]
  refine ⟨⟨by rw [h1]; rfl, by rw [h1]; rfl, fun _ => ⟨by simp, by simp⟩, fun j hj => ⟨fun _ => ?_, fun _ => ?_⟩⟩, rfl⟩
  · rw [h1] at hj
    obtain rfl : j = 0 := by omega
    simp [tableCont]
  · rw [h1] at hj
    obtain rfl : j = 0 := by omega
    simp [tableCont]

variable (oleg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem bitRel_readsAt_zero {lg : ℕ → Letter → CExpr P.R.signature}
    (hl : ∀ o a, a ∈ Cat.letters → BitRel (Cat.plusProgram ws) (lg o a) [false] [false] false) :
    ∀ (w : Word) (off : ℕ), (∀ a ∈ w, a ∈ Cat.letters) →
      BitRel (Cat.plusProgram ws) (Cat.readsAt ws lg off w) (List.replicate w.length false)
        (List.replicate w.length false) false
  | [], off, _ => ⟨rfl, by rw [length_emptyAddr]; rfl, rfl⟩
  | a :: w, off, hw => ⟨[false], _, [false], _, false, false, rfl, rfl, hl off a (hw a (by simp)),
      bitRel_readsAt_zero hl w (off + 1) (fun b hb => hw b (by simp [hb])), rfl⟩

/-- **A local tensor with its legs is unmarked.** -/
theorem bitRel_wrapOcc_zero {lg : ℕ → Letter → CExpr P.R.signature}
    (hl : ∀ o a, a ∈ Cat.letters → BitRel (Cat.plusProgram ws) (lg o a) [false] [false] false)
    (k : Fin P.R.signature.coupons) (u v : Word) (hu : (P.R.signature.input k).length = u.length)
    (hv : (P.R.signature.output k).length = v.length) (hlu : ∀ a ∈ u, a ∈ Cat.letters) (hlv : ∀ a ∈ v, a ∈ Cat.letters) :
    BitRel (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) (List.replicate u.length false)
      (List.replicate v.length false) false :=
  ⟨List.replicate u.length false, false, false, bitRel_readsAt_zero Cat ws hl u 0 hlu,
    ⟨List.replicate v.length false, false, false, ⟨by rw [hu], by rw [hv], rfl⟩,
      bitRel_readsAt_zero Cat ws hl v u.length hlv, rfl⟩, rfl⟩

/-! ## The discs of the readouts and of the equality tensors -/

/-- **A listed readout without absorbed crossings**: its disc marks nothing. -/
theorem termBits_readDisc0 (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) {zs bt : List Bool} {a : Bool}
    (_hz : ∀ z ∈ zs, z = false) (h : termBits Cat ws (Disc.term (plusKinds Cat ws) (readDisc0 Cat ws s k p e)) zs bt a) :
    bt = List.replicate (Cat.wl (Cat.readoutWire s k)).length false ∧ a = false := by
  simp only [readDisc0, Disc.term, Body.term] at h
  obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := h
  simp only [termBits, readCapPiece, ite_true] at h1
  obtain ⟨-, rfl, rfl⟩ := h1
  obtain ⟨b₁, b₂, c₁, c₂, a₃, a₄, hm, rfl, ⟨rfl, -, rfl⟩, ⟨rfl, hb2, rfl⟩, rfl⟩ := h2
  simp only [List.length_nil, List.length_eq_zero_iff] at hb2
  subst hb2
  rw [List.append_nil] at hm
  subst hm
  exact ⟨by simp, by simp⟩

/-- **An equality tensor of the tree** sends its unmarked colour wires to the ports of the discs of the further
subtrees and of the first, unmarked. -/
theorem termBits_eqDisc (s : Bool) (dup : CExpr P.R.signature) (Dr Dt : Disc Letter (Piece P)) {zs bt : List Bool}
    {a : Bool} (hz : ∀ z ∈ zs, z = false)
    (h : termBits Cat ws (Disc.term (plusKinds Cat ws) (eqDisc Cat ws s dup Dr Dt)) zs bt a) :
    ∃ zr zt br bt' ar at', (∀ z ∈ zr, z = false) ∧ (∀ z ∈ zt, z = false) ∧
      termBits Cat ws (Disc.term (plusKinds Cat ws) Dr) zr br ar ∧
      termBits Cat ws (Disc.term (plusKinds Cat ws) Dt) zt bt' at' ∧ bt = br ++ bt' ∧
      (a = true → (ar || at') = true) := by
  simp only [eqDisc, Disc.term, Body.term] at h
  obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := h
  obtain ⟨x, yz, _, _, _, _, rfl, rfl, ⟨rfl, hx, rfl⟩, h1', rfl⟩ := h1
  obtain ⟨y, z, _, _, _, _, rfl, rfl, hy, ⟨rfl, hzl, rfl⟩, rfl⟩ := h1'
  simp only [termBits, dupCupPiece, ite_true] at hy
  obtain ⟨rfl, rfl, rfl⟩ := hy
  obtain ⟨r₁, r₂₃, _, _, _, _, hm, rfl, hr, h2', rfl⟩ := h2
  obtain ⟨r₂, r₃, _, c₃, _, _, rfl, rfl, ht, ⟨rfl, hr3, rfl⟩, rfl⟩ := h2'
  simp only [List.length_nil, List.length_eq_zero_iff] at hr3
  subst hr3
  have hzx := (allFalse_append.1 hz).1
  have hzz := (allFalse_append.1 (allFalse_append.1 hz).2).2
  have hm' : ∀ q ∈ r₁ ++ (r₂ ++ []), q = false := by
    rw [← hm]
    exact allFalse_append.2 ⟨hzx, allFalse_append.2 ⟨allFalse_replicate _, hzz⟩⟩
  obtain ⟨hr1, hr2⟩ := allFalse_append.1 hm'
  refine ⟨r₁, r₂, _, _, _, _, hr1, fun q hq => hr2 q (by simp [hq]), hr, ht, by simp, fun ha => ?_⟩
  simp only [any_false_of hzx, any_false_of hzz, Bool.or_false, Bool.false_or, Bool.or_self, List.any_nil,
    List.any_replicate] at ha
  simp only [Bool.or_eq_true_iff] at ha ⊢
  tauto

/-! ## The detached trees -/

section Detached

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ)

theorem readout_lengths {s : Bool} {k : ℕ} {kk : Fin P.R.signature.coupons} (h : Cat.readout s k = some kk) :
    (P.R.signature.input kk).length = [Cat.colourLetter s false].length ∧
      (P.R.signature.output kk).length = (Cat.wl (Cat.readoutWire s k)).length := by
  obtain ⟨h1, h2⟩ := Cat.readout_words s k kk h
  simp [h1, h2]

/-- **A listed readout with its absorbed crossings** marks wires as its old expansion does, from its unmarked colour
wire. -/
theorem bits_detRead (hL : Cat.WordsListed ws) (hB : Backward ws) (s : Bool) (k j : ℕ)
    (hleg : ∀ o a, a ∈ Cat.letters → BitRel (Cat.plusProgram ws) (oleg i j o a) [false] [false] false) :
    ∀ (d p : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some D →
      ∀ {zs bt : List Bool} {a : Bool}, (∀ z ∈ zs, z = false) →
        termBits Cat ws (Disc.term (plusKinds Cat ws) D) zs bt a →
        ∃ e, Cat.readoutMap ws oleg i s k d p j = some e ∧
          ∃ a', BitRel (Cat.plusProgram ws) e [false] bt a' ∧ (a = true → a' = true)
  | 0, p, G, D, hD, zs, bt, a, hz, h => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨e, he, rfl⟩ := hD
      simp only [PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at he
      obtain ⟨kk, hkk, -⟩ := he
      obtain ⟨rfl, rfl⟩ := termBits_readDisc0 Cat ws s k p _ hz h
      obtain ⟨l1, l2⟩ := readout_lengths Cat hkk
      refine ⟨_, by simp [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hkk], false,
        bitRel_wrapOcc_zero Cat ws hleg kk _ _ l1 l2 (by simp [Cat.colourLetter_mem]) (Cat.wl_listed _), by simp⟩
  | d + 1, p, G, D, hD, zs, bt, a, hz, h => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, hxz, D', hD', rfl⟩ := hD
      obtain ⟨-, hx1, hx2⟩ := readoutSplit_lt hB hxz
      obtain ⟨U, t, aD, zs', hz', hU, hD'', rfl, ia⟩ := termBits_crossWraps Cat ws hL s D' _
        (refsCut_lt Cat ws hB _ _ _ _ hx1) hz h
      obtain ⟨e, he, a', r, ia'⟩ := bits_detRead hL hB s k j hleg d xz.2 _ D' hD' hz' hD''
      have hU' : U.length = (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws xz.1, true)).length := by
        rw [hU, sum_refsCut Cat ws hB _ _ _ _ hx1]
      obtain ⟨a'', r'', ia''⟩ := bitRel_oldCross Cat ws s (Y := (Cat.flatAddr ws xz.1, true))
        (flatAddr_lt_n1_of Cat ws hx1) r hU'
      refine ⟨_, by simp [PlusCatalogue.readoutMap, hxz, he], a'', r'', fun ha => ia'' ?_⟩
      rcases Bool.or_eq_true_iff.mp (ia ha) with h' | h'
      · simp [ia' h']
      · simp [h']

theorem bits_oldTreeCross {s inv : Bool} {p : ℕ} (hp : p < ws.length) {cj : CExpr P.R.signature} {t : List Bool}
    {a : Bool} (hc : BitRel (Cat.plusProgram ws) cj [false] t a) {v : List Bool}
    (hv : v.length = (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).length) :
    ∃ a', BitRel (Cat.plusProgram ws)
      (.comp (.tensor (.identity (Cat.colourPort ws s false))
          (.cup (if inv then (Cat.flatAddr ws p, false) else (Cat.flatAddr ws p, true))))
        (.comp (.tensor (Cat.crossRight ws s false [if inv then (Cat.flatAddr ws p, false) else (Cat.flatAddr ws p, true)])
            (.identity (if inv then (Cat.flatAddr ws p, true) else (Cat.flatAddr ws p, false))))
          (.tensor (.identity (if inv then (Cat.flatAddr ws p, false) else (Cat.flatAddr ws p, true)))
            (.tensor cj (.identity (if inv then (Cat.flatAddr ws p, true) else (Cat.flatAddr ws p, false)))))))
      [false] (v ++ (t ++ v.reverse)) a' ∧ ((a || v.any id) = true → a' = true) := by
  cases inv
  · exact bitRel_oldCross Cat ws s (Y := (Cat.flatAddr ws p, true)) (flatAddr_lt_n1_of Cat ws hp) hc hv
  · exact bitRel_oldCross Cat ws s (Y := (Cat.flatAddr ws p, false)) (flatAddr_lt_n1_of Cat ws hp) hc hv

mutual
/-- **The disc of a subtree marks wires as the old expansion of the subtree does**, from its unmarked colour wires to
the unmarked colour wire of the old map, with the same counter of local tensors. -/
theorem bits_detTree (hL : Cat.WordsListed ws) (hB : Backward ws) (s : Bool)
    (hleg : ∀ j o a, a ∈ Cat.letters → BitRel (Cat.plusProgram ws) (oleg i j o a) [false] [false] false) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detTree Cat ws leg i s t j G = some (D, j') → t.NodesBelow ws.length →
      ∀ {zs bt : List Bool} {a : Bool}, (∀ z ∈ zs, z = false) →
        termBits Cat ws (Disc.term (plusKinds Cat ws) D) zs bt a →
        ∃ e, Cat.treeMap ws oleg i s t j = some (e, j') ∧
          ∃ a', BitRel (Cat.plusProgram ws) e [false] bt a' ∧ (a = true → a' = true)
  | .equality cs, j, G, D, j', hD, hb, zs, bt, a, hz, h => by
      simp only [detTree] at hD
      simp only [PlusCatalogue.treeMap]
      exact bits_detForest hL hB s hleg cs j G D j' hD hb hz h
  | .crossing _ p inv c, j, G, D, j', hD, hb, zs, bt, a, hz, h => by
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨dc, hdc, hdd⟩ := hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdd
      obtain ⟨hp, hbc⟩ := hb
      obtain ⟨U, t', aD, zs', hz', hU, hD', rfl, ia⟩ := termBits_crossWraps Cat ws hL s dc.1 _
        (refsCut_lt Cat ws hB _ _ _ _ hp) hz h
      obtain ⟨e, he, a', r, ia'⟩ := bits_detTree hL hB s hleg c j _ dc.1 dc.2 hdc hbc hz' hD'
      have hU' : U.length = (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).length := by
        rw [hU, sum_refsCut Cat ws hB _ _ _ _ hp]
      obtain ⟨a'', r'', ia''⟩ := bits_oldTreeCross Cat ws hp (s := s) (inv := inv) r hU'
      refine ⟨_, by simp only [PlusCatalogue.treeMap, he, Option.map_some], a'', r'', fun ha => ia'' ?_⟩
      rcases Bool.or_eq_true_iff.mp (ia ha) with h' | h'
      · simp [ia' h']
      · simp [h']
  | .readout _ k p d, j, G, D, j', hD, hb, zs, bt, a, hz, h => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hD
      obtain ⟨D', hD', rfl, rfl⟩ := hD
      obtain ⟨e, he, a', r, ia⟩ := bits_detRead Cat ws oleg leg i hL hB s k j (hleg j) d p G D' hD' hz h
      exact ⟨e, by simp [PlusCatalogue.treeMap, he], a', r, ia⟩
  | .corner _, j, G, D, j', hD, _, zs, bt, a, _, _ => by simp [detTree] at hD

theorem bits_detForest (hL : Cat.WordsListed ws) (hB : Backward ws) (s : Bool)
    (hleg : ∀ j o a, a ∈ Cat.letters → BitRel (Cat.plusProgram ws) (oleg i j o a) [false] [false] false) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detForest Cat ws leg i s cs j G = some (D, j') → cs.NodesBelow ws.length →
      ∀ {zs bt : List Bool} {a : Bool}, (∀ z ∈ zs, z = false) →
        termBits Cat ws (Disc.term (plusKinds Cat ws) D) zs bt a →
        ∃ e, Cat.forestMap ws oleg i s cs j = some (e, j') ∧
          ∃ a', BitRel (Cat.plusProgram ws) e [false] bt a' ∧ (a = true → a' = true)
  | .nil, j, G, D, j', hD, _, zs, bt, a, _, _ => by simp [detForest] at hD
  | .cons t .nil, j, G, D, j', hD, hb, zs, bt, a, hz, h => by
      simp only [detForest] at hD
      simp only [PlusCatalogue.forestMap]
      exact bits_detTree hL hB s hleg t j G D j' hD hb.1 hz h
  | .cons t (.cons t' rest), j, G, D, j', hD, hb, zs, bt, a, hz, h => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, hdp, tj, htj, rj, hrj, hDD⟩ := hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hDD
      obtain ⟨zr, zt, br, bt', ar, at', hzr, hzt, hr, ht, rfl, ia⟩ := termBits_eqDisc Cat ws s dup rj.1 tj.1 hz h
      obtain ⟨et, het, at'', rt, iat⟩ := bits_detTree hL hB s hleg t (j + 1) _ tj.1 tj.2 htj hb.1 hzt ht
      obtain ⟨er, her, ar'', rr, iar⟩ := bits_detForest hL hB s hleg (.cons t' rest) tj.2 G rj.1 rj.2 hrj hb.2 hzr hr
      simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hdp
      obtain ⟨kk, hkk, -⟩ := hdp
      obtain ⟨w1, w2⟩ := Cat.eqDup_words s kk hkk
      have rdup := bitRel_wrapOcc_zero Cat ws (hleg j) kk [Cat.colourLetter s false]
        [Cat.colourLetter s false, Cat.colourLetter s false] (by simp [w1]) (by simp [w2])
        (by simp [Cat.colourLetter_mem]) (by simp [Cat.colourLetter_mem])
      refine ⟨.comp (Cat.wrapOcc ws (oleg i j) kk [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false]) (.tensor er et),
        by simp [PlusCatalogue.forestMap, PlusCatalogue.occAt, hkk, het, her], ar'' || at'',
        ⟨[false, false], false, ar'' || at'', rdup, ⟨[false], [false], br, bt', ar'', at'', rfl, rfl, rr, rt, rfl⟩,
          by simp⟩, fun ha => ?_⟩
      rcases Bool.or_eq_true_iff.mp (ia ha) with h' | h'
      · simp [iar h']
      · simp [iat h']
end

end Detached

/-! ## The string of the old expansion of a tree -/

theorem length_runTgt_any_offset : ∀ (c : CExpr P.R.signature) (o o' : ℕ),
    (runTgt (Cat.plusProgram ws) c o).length = (runTgt (Cat.plusProgram ws) c o').length
  | .comp f g, o, o' => length_runTgt_any_offset g _ _
  | .tensor f g, o, o' => by
      simp only [runTgt, List.length_append]
      rw [length_runTgt_any_offset f o o', length_runTgt_any_offset g (o + leafCount f) (o' + leafCount f)]
  | .occ _, o, o' => by simp [runTgt]
  | .read _, o, o' => by simp [runTgt]
  | .select _, o, o' => by simp [runTgt]
  | .table _ _ _, o, o' => by simp [runTgt]
  | .identity _, o, o' => by simp [runTgt, lettersAt]
  | .cup _, o, o' => by simp [runTgt, lettersAt]
  | .cap _, o, o' => by simp [runTgt]

/-- **Expressions agreeing except at legs of equal lengths** have targets of equal length. -/
theorem length_runTgt_legRel {R : CExpr P.R.signature → CExpr P.R.signature → Prop}
    (hR : ∀ c d, R c d → (runTgt (Cat.plusProgram ws) c 0).length = (runTgt (Cat.plusProgram ws) d 0).length) :
    ∀ {c d : CExpr P.R.signature}, LegRel R c d →
      (runTgt (Cat.plusProgram ws) c 0).length = (runTgt (Cat.plusProgram ws) d 0).length
  | _, _, .plain _ => rfl
  | _, _, .leg h => hR _ _ h
  | _, _, .comp (f := f) (f' := f') (g := g) (g' := g') _ hg => by
      simp only [runTgt]
      rw [length_runTgt_any_offset Cat ws g _ 0, length_runTgt_any_offset Cat ws g' _ 0]
      exact length_runTgt_legRel hR hg
  | _, _, .tensor (f := f) (f' := f') (g := g) (g' := g') hf hg => by
      simp only [runTgt, List.length_append, Nat.zero_add]
      rw [length_runTgt_any_offset Cat ws g _ 0, length_runTgt_any_offset Cat ws g' _ 0,
        length_runTgt_legRel hR hf, length_runTgt_legRel hR hg]

/-- **The old expansion of a covered tree with markers on its legs ends at the string of its dual items.** -/
theorem treeMap_legTag_length (hl : Cat.WordsListed ws) (hold : Cat.OldWords ws) (i : ℕ) {s : Bool} {t : RTree}
    (htc : Cat.TreeCovered ws s t) {j j' : ℕ} {e : CExpr P.R.signature} {l : List Item}
    (he : Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j')) (hlt : t.items = some l) :
    (runTgt (Cat.plusProgram ws) e 0).length =
      ((Cat.ports ws (dualItems l)).flatMap (portWordAt (Cat.plusProgram ws))).length := by
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram ws)
      (Cat.idLeg ws i j o a) [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr ws a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr ws a ha])
  obtain ⟨l₂, tm, hl₂, htm, ttm⟩ := PlusCatalogue.typed_treeMap (Cat.idLeg ws) hleg hl hold i s t j htc
  rw [hlt] at hl₂
  cases hl₂
  have hrel := treeMap_legRel Cat ws (leg₁ := Cat.legTag ws) (leg₂ := Cat.idLeg ws) i s t j
  rw [he, htm] at hrel
  obtain ⟨hr, -⟩ := Option.rel_some_some.mp hrel
  rw [length_runTgt_legRel Cat ws (R := LegPair (Cat.legTag ws) (Cat.idLeg ws)) ?_ hr,
    (CExpr.Typed.lengths ttm 0).2]
  · simp [PlusCatalogue.pw, portW, List.length_flatMap]
  · rintro c d ⟨i', j'', o, a, rfl, rfl⟩
    simp only [PlusCatalogue.legTag, PlusCatalogue.idLeg, runTgt, List.length_map, List.length_range, lettersAt]
    exact portWordAt_flip_length _ (Cat.leafAddr ws a, false)

/-! ## The old expansion of a detached tree exists where its disc does -/

section DetachedExists

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ)

theorem detRead_old (s : Bool) (k j : ℕ) : ∀ (d p : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)),
    detRead Cat ws leg i s k d p j G = some D → ∃ e, Cat.readoutMap ws oleg i s k d p j = some e
  | 0, p, G, D, hD => by
      simp only [detRead, Option.map_eq_some_iff, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hD
      obtain ⟨e, ⟨kk, hkk, -⟩, -⟩ := hD
      simp [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hkk]
  | d + 1, p, G, D, hD => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, hxz, D', hD', -⟩ := hD
      obtain ⟨e, he⟩ := detRead_old s k j d xz.2 _ D' hD'
      simp [PlusCatalogue.readoutMap, hxz, he]

mutual
theorem detTree_old (s : Bool) : ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
    detTree Cat ws leg i s t j G = some (D, j') → (∃ e, Cat.treeMap ws oleg i s t j = some (e, j')) ∧ t.items.isSome
  | .equality cs, j, G, D, j', hD => by
      simp only [detTree] at hD
      simp only [PlusCatalogue.treeMap, RTree.items]
      exact detForest_old s cs j G D j' hD
  | .crossing _ p inv c, j, G, D, j', hD => by
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨dc, hdc, hdd⟩ := hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdd
      obtain ⟨⟨e, he⟩, hi⟩ := detTree_old s c j _ dc.1 dc.2 hdc
      refine ⟨by simp [PlusCatalogue.treeMap, he], ?_⟩
      simp only [RTree.items, Option.isSome_map]
      exact hi
  | .readout _ k p d, j, G, D, j', hD => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hD
      obtain ⟨D', hD', rfl, rfl⟩ := hD
      obtain ⟨e, he⟩ := detRead_old Cat ws oleg leg i s k j d p G D' hD'
      exact ⟨⟨e, by simp [PlusCatalogue.treeMap, he]⟩, by simp [RTree.items]⟩
  | .corner _, j, G, D, j', hD => by simp [detTree] at hD

theorem detForest_old (s : Bool) : ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
    detForest Cat ws leg i s cs j G = some (D, j') →
      (∃ e, Cat.forestMap ws oleg i s cs j = some (e, j')) ∧ cs.items.isSome
  | .nil, j, G, D, j', hD => by simp [detForest] at hD
  | .cons t .nil, j, G, D, j', hD => by
      simp only [detForest] at hD
      obtain ⟨he, hi⟩ := detTree_old s t j G D j' hD
      refine ⟨by simpa only [PlusCatalogue.forestMap] using he, ?_⟩
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hi
      simp [RForest.items, hl]
  | .cons t (.cons t' rest), j, G, D, j', hD => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, hdp, tj, htj, rj, hrj, hDD⟩ := hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hDD
      obtain ⟨⟨et, het⟩, hit⟩ := detTree_old s t (j + 1) _ tj.1 tj.2 htj
      obtain ⟨⟨er, her⟩, hir⟩ := detForest_old s (.cons t' rest) tj.2 G rj.1 rj.2 hrj
      simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hdp
      obtain ⟨kk, hkk, -⟩ := hdp
      refine ⟨by simp [PlusCatalogue.forestMap, PlusCatalogue.occAt, hkk, het, her], ?_⟩
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hit
      obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp hir
      simp only [RForest.items] at hl' ⊢
      simp [hl, hl']
end

end DetachedExists

/-! ## The node of a detached tree -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
  (G : List ℕ) (env : ℕ → NodeParts P) (oenv : ℕ → Option (CExpr P.R.signature)) (i : ℕ)

/-- **The map of a detached tree** (Section 14.10): the disc of the tree, its last local tensor the inclusion of the
wire with the two equality tensors of the loop, marks wires as the old expansion of the tree does: the colour wires are
unmarked, the string of the tree passes the colour of its side. -/
theorem nodeBitsIncl_detached (hL : Cat.WordsListed ws) (hB : Backward ws) (t : RTree) (w : ℕ)
    (hleg : ∀ j o a, a ∈ Cat.letters → BitRel (Cat.plusProgram ws) (oleg i j o a) [false] [false] false)
    (hb : t.NodesBelow ws.length)
    (hYn : ∀ l, t.items = some l → ∀ q ∈ Cat.ports ws (dualItems l), q.1 < Cat.n1 ws)
    (hlenY : ∀ (m : Letter) (e : CExpr P.R.signature) (j' : ℕ) (l : List Item), (K.detached t ws w).src = [m] →
      Cat.treeMap ws oleg i (Cat.side m) t 2 = some (e, j') → t.items = some l →
      (runTgt (Cat.plusProgram ws) e 0).length =
        ((Cat.ports ws (dualItems l)).flatMap (portWordAt (Cat.plusProgram ws))).length) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.detached t w))
      (Cat.nodePlus ws oleg K legs oenv i (.detached t w)) := by
  simp only [nodeParts]
  split
  · rename_i m hsrc
    split
    · rename_i Δ hΔ
      have hΔ' := hΔ
      simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ'
      obtain ⟨incl, hi, one, ho, dt, hdt, two, htw, rfl⟩ := hΔ'
      simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hi ho htw
      obtain ⟨k₁, hk₁, -⟩ := hi
      obtain ⟨k₂, hk₂, -⟩ := ho
      obtain ⟨k₃, hk₃, -⟩ := htw
      obtain ⟨⟨e, he⟩, hit⟩ := detTree_old Cat ws oleg leg i (Cat.side m) t 2 G dt.1 dt.2 hdt
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hit
      set sd := Cat.side m
      set Y := Cat.ports ws (dualItems l)
      have hold : Cat.nodePlus ws oleg K legs oenv i (.detached t w) = some
          (.comp (Cat.wrapOcc ws (oleg i 0) k₁ (Cat.wl m) [Cat.colourLetter sd true, Cat.colourLetter sd false])
            (.comp (.tensor (.identity (Cat.colourPort ws sd true))
                (.tensor (.comp (Cat.wrapOcc ws (oleg i 1) k₂ [] [Cat.colourLetter sd false]) e)
                  (.identity (Cat.colourPort ws sd false))))
              (.comp (.tensor (.identity (Cat.colourPort ws sd true)) (Cat.crossLeft ws sd false Y))
                (.tensor (Cat.wrapOcc ws (oleg i dt.2) k₃ [Cat.colourLetter sd true, Cat.colourLetter sd false] [])
                  (Cat.idPorts ws Y))))) := by
        simp [PlusCatalogue.nodePlus, hsrc, PlusCatalogue.occAt, hk₁, hk₂, hk₃, he, hl, sd, Y]
      rw [hold]
      refine nodeBitsIncl_discParts Cat ws fun bs bt act h => ?_
      obtain ⟨mid, a₁, a₂, htop, hrest, rfl⟩ := h
      simp only [termBits, topPiece, ite_true] at htop
      obtain ⟨rfl, rfl, rfl⟩ := htop
      have hdt' := termBits_tensor_nil' Cat ws hrest
      obtain ⟨e', he', a', r, ia⟩ := bits_detTree Cat ws oleg leg i hL hB sd hleg t 2 G dt.1 dt.2 hdt hb
        (allFalse_replicate _) hdt'
      rw [he] at he'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj he')
      have hemp := portWordAt_emptyAddr (Cat := Cat) (ws := ws)
      have hY : bt.length = (Y.flatMap (portWordAt (Cat.plusProgram ws))).length := by
        rw [(bitRel_length e r 0).2, hlenY m e dt.2 l hsrc he hl]
      obtain ⟨w11, w12⟩ := Cat.inclusion_words sd m k₁ hk₁
      obtain ⟨w21, w22⟩ := Cat.eqOne_words sd k₂ hk₂
      obtain ⟨w31, w32⟩ := Cat.eqTwo_words sd k₃ hk₃
      have rI := bitRel_wrapOcc_zero Cat ws (hleg 0) k₁ (Cat.wl m) [Cat.colourLetter sd true, Cat.colourLetter sd false]
        (by simp [w11]) (by simp [w12]) (Cat.wl_listed m) (by simp [Cat.colourLetter_mem])
      have rO := bitRel_wrapOcc_zero Cat ws (hleg 1) k₂ [] [Cat.colourLetter sd false]
        (by simp [w21]) (by simp [w22]) (by simp) (by simp [Cat.colourLetter_mem])
      have rT := bitRel_wrapOcc_zero Cat ws (hleg dt.2) k₃ [Cat.colourLetter sd true, Cat.colourLetter sd false] []
        (by simp [w31]) (by simp [w32]) (by simp [Cat.colourLetter_mem]) (by simp)
      have rC := bitRel_crossLeft Cat ws sd false Y (hYn l hl) bt hY
      have rId := bitRel_idPorts_of Cat ws hemp Y bt hY
      refine ⟨_, ⟨[false, false], false, _, rI,
        ⟨[false] ++ (bt ++ [false]), _, _,
          ⟨[false], [] ++ [false], [false], bt ++ [false], _, _, rfl, rfl,
            ⟨rfl, by rw [length_colourPort]; rfl, rfl⟩,
            ⟨[], [false], bt, [false], _, _, rfl, rfl, ⟨[false], false, a', rO, r, rfl⟩,
              ⟨rfl, by rw [length_colourPort]; rfl, rfl⟩, rfl⟩, rfl⟩,
          ⟨[false] ++ (false :: bt), _, _,
            ⟨[false], bt ++ [false], [false], false :: bt, _, _, rfl, rfl,
              ⟨rfl, by rw [length_colourPort]; rfl, rfl⟩, rC, rfl⟩,
            ⟨[false, false], bt, [], bt, _, _, rfl, rfl, rT, rId, rfl⟩, rfl⟩, rfl⟩, rfl⟩, fun ha => ?_⟩
      simp_all
    · exact nodeBitsIncl_none Cat ws _
  · exact nodeBitsIncl_none Cat ws _

/-- **The map of a detached tree, against the expansion with a marker on every leg**: the markers are unmarked, and
the old string of a covered tree is that of its dual items. -/
theorem nodeBitsIncl_detached_tagged (hL : Cat.WordsListed ws) (hold : Cat.OldWords ws) (hB : Backward ws)
    (t : RTree) (w : ℕ) (hb : t.NodesBelow ws.length)
    (hYn : ∀ l, t.items = some l → ∀ q ∈ Cat.ports ws (dualItems l), q.1 < Cat.n1 ws)
    (htc : ∀ m, (K.detached t ws w).src = [m] → Cat.TreeCovered ws (Cat.side m) t) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.detached t w))
      (Cat.nodePlus ws (Cat.legTag ws) K legs oenv i (.detached t w)) :=
  nodeBitsIncl_detached (Cat := Cat) (ws := ws) (oleg := Cat.legTag ws) (leg := leg) (K := K) (legs := legs)
    (G := G) (env := env) (oenv := oenv) (i := i) hL hB t w (fun j o a ha => bitRel_legTag Cat ws i j o ha) hb hYn
    (fun m e j' l hs he hl => treeMap_legTag_length Cat ws hL hold i (htc m hs) he hl)

end SymPlGH.Paper.Section14Composite
