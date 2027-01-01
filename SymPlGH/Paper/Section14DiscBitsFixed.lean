module

public import SymPlGH.Paper.Section14DiscBitsDetached
public import SymPlGH.Paper.Section14RecordPlusValueLaws
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt
public import SymPlGH.Paper.Section14RecordPlusValueSides

/-!
# Marked wires through the fixed tensors, the fixed maps and the maps of the rotated forms (Section 14.10, Lemma 14.55)

A fixed tensor and a fixed map are one local tensor with its legs in the front (C1, `m = 0`): unmarked at its
boundary and inactive, as the local tensor of the expansion with its legs is (`nodeBitsIncl_fixed`,
`nodeBitsIncl_fixedMap`).

The disc of the map of a rotated form (`rotDisc`) marks wires as the expansion of the node does
(`nodeBitsIncl_rotMap`): the inclusions and the adjoints of the inclusions are local tensors, so the wires of the sides
and the colour wires are unmarked; the crossings of the colour wires pass the marking of each factor of `Y^∨`, and the
wraps put a list and its reverse round the marking of the disc of the map of the form; the pairing forces the turned
prefix. On the expansion the cup of `Y^∨` carries the same list, each side passes it with its current unmarked (the
transport of the current past `Y^∨`, the colour passing its string), and the cap of `Y` closes it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Fixed tensors and fixed maps -/

/-- **One local tensor with its legs in the front** marks wires as a local tensor of the expansion with unmarked legs
does. -/
theorem nodeBitsIncl_localParts {x y : CExpr P.R.signature} {U V : Word}
    (hy : BitRel (Cat.plusProgram ws) y (List.replicate U.length false) (List.replicate V.length false) false) :
    NodeBitsIncl Cat ws (localParts x U V) (some y) := by
  have ha : BitsIncl Cat ws (.atom (localPiece x U V)) y := by
    intro bs bt act h
    simp only [termBits, localPiece, ite_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨false, hy, id⟩
  have hd : BitsIncl Cat ws (Disc.term (plusKinds Cat ws) (.local U (some (.atom (localPiece x U V))) (.leg V .nil))) y := by
    intro bs bt act h
    simp only [Disc.term, Body.term] at h
    obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := termBits_comp.mp h
    simp only [termBits, localPiece, ite_true] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    obtain ⟨b₁, b₂, c₁, c₂, a₃, a₄, hm, rfl, hV, hn, rfl⟩ := termBits_tensor.mp h2
    obtain ⟨rfl, hl, rfl⟩ := termBits_ident.mp hV
    obtain ⟨rfl, hl', rfl⟩ := termBits_ident.mp hn
    simp only [List.length_nil, List.length_eq_zero_iff] at hl'
    subst hl'
    rw [List.append_nil] at hm
    subst hm
    exact ⟨false, by simpa using hy, fun ha => by simp at ha⟩
  refine ⟨fun Δ e => ?_, fun b e => ?_, fun t e => ?_⟩
  · cases e; exact ⟨y, rfl, hd⟩
  · cases e; exact ⟨y, rfl, bitsIncl_tensor_nil Cat ws hd⟩
  · cases e; exact ⟨y, rfl, ha⟩

variable (leg oleg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P)
  (oenv : ℕ → Option (CExpr P.R.signature)) (i : ℕ)

/-- **The local tensor of a fixed tensor or of a fixed map with its legs**, on the strings of its source and
target. -/
theorem nodeBitsIncl_fixedOcc (t : ℕ) (s g : List ℕ)
    (hleg : ∀ o a, a ∈ Cat.letters → BitRel (Cat.plusProgram ws) (oleg i 0 o a) [false] [false] false) :
    NodeBitsIncl Cat ws
      (match Cat.occSelAt ws leg i 0 (Cat.fixed t (legWord ws s) (legWord ws g))
          (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)) with
        | some x => localParts x (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
        | none => ⟨none, none, none⟩)
      (Cat.occSelAt ws oleg i 0 (Cat.fixed t (legWord ws s) (legWord ws g))
        (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))) := by
  split
  · rename_i x hx
    simp only [PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hx
    obtain ⟨kk, hk, -⟩ := hx
    obtain ⟨w1, w2⟩ := Cat.fixed_words _ _ _ kk hk
    simp only [PlusCatalogue.occSelAt, PlusCatalogue.occAt, hk, Option.map_some]
    exact nodeBitsIncl_localParts Cat ws (bitRel_wrapOcc_zero Cat ws hleg kk _ _
      (by rw [w1]; simp [PlusCatalogue.flatW]) (by rw [w2]; simp [PlusCatalogue.flatW])
      (flatW_in_letters Cat _) (flatW_in_letters Cat _))
  · exact nodeBitsIncl_none Cat ws _

/-- **A fixed tensor**: its local tensor with its legs, unmarked. -/
theorem nodeBitsIncl_fixed (t : ℕ) (s g : List ℕ)
    (hleg : ∀ o a, a ∈ Cat.letters → BitRel (Cat.plusProgram ws) (oleg i 0 o a) [false] [false] false) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.fixed t s g))
      (Cat.nodePlus ws oleg K legs oenv i (.fixed t s g)) :=
  nodeBitsIncl_fixedOcc Cat ws leg oleg i t s g hleg

/-- **A fixed map**: its local tensor with its legs, unmarked. -/
theorem nodeBitsIncl_fixedMap (t : ℕ) (s g : List ℕ)
    (hleg : ∀ o a, a ∈ Cat.letters → BitRel (Cat.plusProgram ws) (oleg i 0 o a) [false] [false] false) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.fixedMap t s g))
      (Cat.nodePlus ws oleg K legs oenv i (.fixedMap t s g)) :=
  nodeBitsIncl_fixedOcc Cat ws leg oleg i t s g hleg

/-! ## The disc of the map of a rotated form -/

section RotDisc

variable {Cat ws}

theorem any_replicate_false (n : ℕ) : (List.replicate n false).any id = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem termBits_local {a : Piece P} (ha : a.kind = .local) {bs bt : List Bool} {act : Bool} :
    termBits Cat ws (.atom a) bs bt act ↔
      bs = List.replicate a.src.length false ∧ bt = List.replicate a.tgt.length false ∧ act = false := by
  simp only [termBits, ha, ite_true]

/-- A local tensor in its port beside the identity of a word before it. -/
theorem termBits_identAtom {w : Word} {x : Piece P} (hx : x.kind = .local) {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (.tensor (.ident w) (.atom x)) bs bt a) :
    ∃ v : List Bool, v.length = w.length ∧ bs = v ++ List.replicate x.src.length false ∧
      bt = v ++ List.replicate x.tgt.length false ∧ a = v.any id := by
  obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, hi, ha, rfl⟩ := termBits_tensor.mp h
  obtain ⟨rfl, hl, rfl⟩ := termBits_ident.mp hi
  rw [termBits_local hx] at ha
  obtain ⟨rfl, rfl, rfl⟩ := ha
  exact ⟨_, hl, rfl, rfl, by simp⟩

/-- A local tensor in its port beside the identity of a word after it. -/
theorem termBits_atomIdent {w : Word} {x : Piece P} (hx : x.kind = .local) {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (.tensor (.atom x) (.ident w)) bs bt a) :
    ∃ v : List Bool, v.length = w.length ∧ bs = List.replicate x.src.length false ++ v ∧
      bt = List.replicate x.tgt.length false ++ v ∧ a = v.any id := by
  obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, ha, hi, rfl⟩ := termBits_tensor.mp h
  obtain ⟨rfl, hl, rfl⟩ := termBits_ident.mp hi
  rw [termBits_local hx] at ha
  obtain ⟨rfl, rfl, rfl⟩ := ha
  exact ⟨_, hl, rfl, rfl, by simp⟩

/-- A construction (C1) with one disc and a local tensor in its port. -/
theorem termBits_localDisc {p : Word} {l : Term Letter (Piece P)} {Δ : Disc Letter (Piece P)} {bs bt : List Bool}
    {a : Bool} (h : termBits Cat ws (Disc.term (plusKinds Cat ws) (.local p (some l) (.disc Δ .nil))) bs bt a) :
    ∃ m a₁ aD, termBits Cat ws l bs m a₁ ∧ termBits Cat ws (Disc.term (plusKinds Cat ws) Δ) m bt aD ∧
      a = (a₁ || aD) := by
  simp only [Disc.term, Body.term] at h
  obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := termBits_comp.mp h
  exact ⟨m, a₁, a₂, h1, termBits_tensor_nil' Cat ws h2, rfl⟩

/-- **The crossings of the colour wires of one side with a port** pass the marking of the port; the colour wires are
unmarked. -/
theorem termBits_sideChi {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws) :
    ∀ (o : Option (RotSide P)) {bs bt : List Bool} {a : Bool}, termBits Cat ws (sideChi Cat ws q o) bs bt a →
      ∃ u : List Bool, u.length = (portWordAt (Cat.plusProgram ws) q).length ∧
        bs = List.replicate (rotSideColours Cat o).length false ++ u ∧
        bt = u ++ List.replicate (rotSideColours Cat o).length false ∧ a = u.any id
  | none, bs, bt, a, h => by
      obtain ⟨rfl, hl, rfl⟩ := termBits_ident.mp h
      exact ⟨bt, by simpa [PlusCatalogue.pws] using hl, by simp [rotSideColours], by simp [rotSideColours], by simp⟩
  | some sp, bs, bt, a, h => by
      obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := termBits_comp.mp h
      obtain ⟨x, y, x', y', a₃, a₄, rfl, rfl, hx, hy, rfl⟩ := termBits_tensor.mp h1
      obtain ⟨rfl, hxl, rfl⟩ := termBits_ident.mp hx
      rw [termBits_atom_of (by simp [crossPiece])] at hy
      obtain ⟨b, hb, rfl, rfl, rfl⟩ := (bitRel_crossRight_one Cat ws sp.side false hq).1 hy
      obtain ⟨c, d, c', d', a₅, a₆, hm, rfl, hc, hd, rfl⟩ := termBits_tensor.mp h2
      rw [termBits_atom_of (by simp [crossDualPiece])] at hc
      obtain ⟨b', hb', rfl, rfl, rfl⟩ := bitRel_crossDual_one Cat ws sp.side hq hc
      obtain ⟨rfl, hdl, rfl⟩ := termBits_ident.mp hd
      simp only [List.length_cons, List.length_nil] at hxl hdl
      obtain ⟨x₀, rfl⟩ := List.length_eq_one_iff.mp hxl
      simp only [List.singleton_append, List.cons_append, List.nil_append, List.cons.injEq] at hm
      obtain ⟨rfl, hm⟩ := hm
      obtain ⟨rfl, rfl⟩ := List.append_inj hm (by rw [hb, hb'])
      exact ⟨b, hb, by simp [rotSideColours, colourPair], by simp [rotSideColours, colourPair], by simp⟩

/-- **The crossings of a wrap of a rotation**: the colour wires of both sides pass the marking of the port, unmarked. -/
theorem termBits_rotChi {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws) (oR oL : Option (RotSide P)) {bs bt : List Bool}
    {a : Bool} (h : termBits Cat ws (rotChi Cat ws oR oL q) bs bt a) :
    ∃ u : List Bool, u.length = (portWordAt (Cat.plusProgram ws) q).length ∧
      bs = List.replicate (rotSideColours Cat oR ++ rotSideColours Cat oL).length false ++ u ∧
      bt = u ++ List.replicate (rotSideColours Cat oR ++ rotSideColours Cat oL).length false ∧ a = u.any id := by
  obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := termBits_comp.mp h
  obtain ⟨b₁, b₂, c₁, c₂, a₃, a₄, rfl, rfl, hi, hL, rfl⟩ := termBits_tensor.mp h1
  obtain ⟨rfl, hb1, rfl⟩ := termBits_ident.mp hi
  obtain ⟨u, hu, rfl, rfl, rfl⟩ := termBits_sideChi hq oL hL
  obtain ⟨d₁, d₂, e₁, e₂, a₅, a₆, hm, rfl, hR, hi2, rfl⟩ := termBits_tensor.mp h2
  obtain ⟨rfl, hd2, rfl⟩ := termBits_ident.mp hi2
  obtain ⟨u', hu', rfl, rfl, rfl⟩ := termBits_sideChi hq oR hR
  rw [← List.append_assoc] at hm
  obtain ⟨hm1, rfl⟩ := List.append_inj' hm (by simp [hd2])
  obtain ⟨rfl, rfl⟩ := List.append_inj hm1 (by simp [hb1])
  refine ⟨u, hu, by rw [List.length_append, List.replicate_add, List.append_assoc],
    by rw [List.length_append, List.replicate_add, List.append_assoc], by simp [any_replicate_false]⟩

/-- **One wrap of a rotation** by a port round a disc whose port is the colour wires of the two sides: the colour wires
are unmarked, and the marking of the port and its reverse stand round that of the disc inside. -/
theorem termBits_rotWrap (hL : Cat.WordsListed ws) {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws)
    (oR oL : Option (RotSide P)) {D : Disc Letter (Piece P)} {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (Disc.term (plusKinds Cat ws) (.wrap (rotSideColours Cat oR ++ rotSideColours Cat oL)
      (Cat.pws ws [q]) (rotChi Cat ws oR oL q) D)) bs bt a) :
    bs = List.replicate (rotSideColours Cat oR ++ rotSideColours Cat oL).length false ∧
      ∃ u t aD, u.length = (portWordAt (Cat.plusProgram ws) q).length ∧
        termBits Cat ws (Disc.term (plusKinds Cat ws) D)
          (List.replicate (rotSideColours Cat oR ++ rotSideColours Cat oL).length false) t aD ∧
        bt = u ++ (t ++ u.reverse) ∧ (a = true → (aD || u.any id) = true) := by
  have hX : Cat.Listed (Cat.pws ws [q]) := listed_pws Cat ws hL _
  have hXl : (Cat.pws ws [q]).length = (portWordAt (Cat.plusProgram ws) q).length := by
    simp [PlusCatalogue.pws]
  simp only [Disc.term] at h
  obtain ⟨m₁, a₁, a₂₃, h1, h23, rfl⟩ := termBits_comp.mp h
  obtain ⟨x, y, x', y', a₀, a₀', rfl, rfl, hx, hy, rfl⟩ := termBits_tensor.mp h1
  obtain ⟨rfl, hxl, rfl⟩ := termBits_ident.mp hx
  obtain ⟨rfl, u, hu, rfl, rfl⟩ := termBits_cup Cat ws hX hy
  obtain ⟨m₂, a₂, a₃, h2, h3, rfl⟩ := termBits_comp.mp h23
  obtain ⟨c, d, c', d', a₄, a₅, hm1, rfl, hchi, hd, rfl⟩ := termBits_tensor.mp h2
  obtain ⟨rfl, hdl, rfl⟩ := termBits_ident.mp hd
  rw [length_dualStr_plus] at hdl
  rw [← List.append_assoc] at hm1
  obtain ⟨hc, rfl⟩ := List.append_inj' hm1 (by rw [List.length_reverse, hu, hdl])
  subst hc
  obtain ⟨u₀, hu₀, he, rfl, rfl⟩ := termBits_rotChi hq oR oL hchi
  obtain ⟨hx0, rfl⟩ := List.append_inj he (by simpa using hxl)
  subst hx0
  obtain ⟨e, fg, e', g', a₆, a₇, hm2, rfl, he1, h3', rfl⟩ := termBits_tensor.mp h3
  obtain ⟨rfl, hel, rfl⟩ := termBits_ident.mp he1
  obtain ⟨g₁, g₂, t, g₂', a₈, a₉, rfl, rfl, hD, hg2, rfl⟩ := termBits_tensor.mp h3'
  obtain ⟨rfl, hg2l, rfl⟩ := termBits_ident.mp hg2
  rw [length_dualStr_plus] at hg2l
  rw [List.append_assoc] at hm2
  obtain ⟨rfl, hm2'⟩ := List.append_inj hm2 (by rw [hel, hu])
  obtain ⟨rfl, rfl⟩ := List.append_inj' hm2' (by rw [hg2l, List.length_reverse, hu])
  refine ⟨by simp, u, t, a₈, by rw [hu, hXl], hD, rfl, fun ha => ?_⟩
  simp only [List.any_append, List.any_reverse, any_replicate_false, Bool.or_false, Bool.false_or, Bool.or_self,
    List.any_nil, Bool.or_eq_true] at ha ⊢
  tauto

/-- **The wraps of a rotation by a list of ports**: the marking of the ports, a list and its reverse, round that of
the disc inside, whose colour wires are unmarked. -/
theorem termBits_rotWraps (hL : Cat.WordsListed ws) (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) :
    ∀ (D : List (ℕ × Bool)), (∀ q ∈ D, q.1 < Cat.n1 ws) → ∀ {bs bt : List Bool} {a : Bool},
      termBits Cat ws (Disc.term (plusKinds Cat ws) (rotWraps Cat ws oR oL D Δ)) bs bt a →
      ∃ U t aD, termBits Cat ws (Disc.term (plusKinds Cat ws) Δ) bs t aD ∧ U.length = (Cat.pws ws D).length ∧
        bt = U ++ (t ++ U.reverse) ∧ (a = true → (aD || U.any id) = true) ∧
        (D ≠ [] → bs = List.replicate (rotSideColours Cat oR ++ rotSideColours Cat oL).length false)
  | [], _, bs, bt, a, h => ⟨[], bt, a, h, rfl, by simp, fun ha => by simp [ha], fun h => absurd rfl h⟩
  | q :: D, hD, bs, bt, a, h => by
      have h' : termBits Cat ws (Disc.term (plusKinds Cat ws) (.wrap (rotSideColours Cat oR ++ rotSideColours Cat oL)
          (Cat.pws ws [q]) (rotChi Cat ws oR oL q) (rotWraps Cat ws oR oL D Δ))) bs bt a := h
      obtain ⟨rfl, u, t', aD', hu, hD', rfl, ia⟩ := termBits_rotWrap hL (hD q (by simp)) oR oL h'
      obtain ⟨U, t, aD, hΔ, hU, rfl, ia', -⟩ :=
        termBits_rotWraps hL oR oL Δ D (fun q' h'' => hD q' (by simp [h''])) hD'
      refine ⟨u ++ U, t, aD, hΔ, ?_, by simp, fun ha => ?_, fun _ => rfl⟩
      · simp only [PlusCatalogue.pws, List.flatMap_cons, List.length_append] at hU ⊢; omega
      · have h1 := ia ha
        simp only [Bool.or_eq_true, List.any_append] at h1 ia' ⊢
        tauto

variable (Cat) in
/-- The parts of a side of a rotation are local tensors on the colour wires of its side. -/
def SideLocal : Option (RotSide P) → Prop
  | none => True
  | some sp => sp.incl.kind = .local ∧ sp.adj.kind = .local ∧ sp.incl.tgt = colourPair Cat sp.side ∧
      sp.adj.src = colourPair Cat sp.side

/-- **The inclusions of the wires of the sides** are unmarked: they leave the colour wires unmarked. -/
theorem termBits_incl {oR oL : Option (RotSide P)} (hR : SideLocal Cat oR) (hL : SideLocal Cat oL)
    {Δ : Disc Letter (Piece P)} {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (Disc.term (plusKinds Cat ws) (inclR oR oL (inclL Cat oR oL Δ))) bs bt a) :
    ∃ m aD, termBits Cat ws (Disc.term (plusKinds Cat ws) Δ) m bt aD ∧
      (m = List.replicate (rotSideColours Cat oR ++ rotSideColours Cat oL).length false →
        bs = List.replicate ((sideSrc oR).length + (sideSrc oL).length) false) ∧ (a = true → aD = true) := by
  cases oR with
  | none =>
    cases oL with
    | none => exact ⟨bs, a, h, fun e => by simpa [sideSrc, rotSideColours] using e, id⟩
    | some sL =>
      obtain ⟨hk, -, -, -⟩ := hL
      obtain ⟨m, a₁, aD, hl, hΔ, rfl⟩ := termBits_localDisc h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := termBits_identAtom hk hl
      obtain rfl : v = [] := List.length_eq_zero_iff.mp (by simpa [rotSideColours] using hv)
      exact ⟨_, aD, hΔ, fun _ => by simp [sideSrc], fun ha => by simpa using ha⟩
  | some sR =>
    obtain ⟨hkR, -, htR, -⟩ := hR
    cases oL with
    | none =>
      obtain ⟨m, a₁, aD, hl, hΔ, rfl⟩ := termBits_localDisc h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := termBits_atomIdent hkR hl
      obtain rfl : v = [] := List.length_eq_zero_iff.mp (by simpa [sideSrc] using hv)
      exact ⟨_, aD, hΔ, fun _ => by simp [sideSrc], fun ha => by simpa using ha⟩
    | some sL =>
      obtain ⟨hkL, -, -, -⟩ := hL
      obtain ⟨m, a₁, aD₁, hl, hΔ₁, rfl⟩ := termBits_localDisc h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := termBits_atomIdent hkR hl
      obtain ⟨m', a₂, aD, hl', hΔ, rfl⟩ := termBits_localDisc hΔ₁
      obtain ⟨v', hv', hm, rfl, rfl⟩ := termBits_identAtom hkL hl'
      obtain ⟨rfl, rfl⟩ := List.append_inj hm (by rw [hv', htR]; simp [rotSideColours])
      exact ⟨_, aD, hΔ, fun _ => by simp [sideSrc],
        fun ha => by simpa [any_replicate_false] using ha⟩

/-- **The adjoints of the inclusions of the wires of the targets of the sides** are unmarked: the disc of the map of
the form is read on unmarked wires. -/
theorem termBits_adj {oR oL : Option (RotSide P)} (hR : SideLocal Cat oR) (hL : SideLocal Cat oL)
    {dJ : Disc Letter (Piece P)} {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (Disc.term (plusKinds Cat ws) (adjL Cat oR oL (adjR Cat oR oL dJ))) bs bt a) :
    ∃ m aJ, termBits Cat ws (Disc.term (plusKinds Cat ws) dJ) m bt aJ ∧
      (bs = List.replicate (rotSideColours Cat oR ++ rotSideColours Cat oL).length false →
        m = List.replicate ((sideTgt oR).length + (sideTgt oL).length) false) ∧ (a = true → aJ = true) := by
  cases oR with
  | none =>
    cases oL with
    | none => exact ⟨bs, a, h, fun e => by simpa [sideTgt, rotSideColours] using e, id⟩
    | some sL =>
      obtain ⟨-, hk, -, -⟩ := hL
      obtain ⟨m, a₁, aD, hl, hΔ, rfl⟩ := termBits_localDisc h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := termBits_identAtom hk hl
      obtain rfl : v = [] := List.length_eq_zero_iff.mp (by simpa [rotSideColours] using hv)
      exact ⟨_, aD, hΔ, fun _ => by simp [sideTgt], fun ha => by simpa using ha⟩
  | some sR =>
    obtain ⟨-, hkR, -, hsR⟩ := hR
    cases oL with
    | none =>
      obtain ⟨m, a₁, aD, hl, hΔ, rfl⟩ := termBits_localDisc h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := termBits_atomIdent hkR hl
      obtain rfl : v = [] := List.length_eq_zero_iff.mp (by simpa [sideTgt] using hv)
      exact ⟨_, aD, hΔ, fun _ => by simp [sideTgt], fun ha => by simpa using ha⟩
    | some sL =>
      obtain ⟨-, hkL, -, -⟩ := hL
      obtain ⟨m, a₁, aD₁, hl, hΔ₁, rfl⟩ := termBits_localDisc h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := termBits_identAtom hkL hl
      obtain ⟨m', a₂, aD, hl', hΔ, rfl⟩ := termBits_localDisc hΔ₁
      obtain ⟨v', hv', hm, rfl, rfl⟩ := termBits_atomIdent hkR hl'
      obtain ⟨rfl, rfl⟩ := List.append_inj hm (by rw [hv, hsR]; simp [rotSideColours])
      exact ⟨_, aD, hΔ, fun _ => by simp [sideTgt],
        fun ha => by simpa [any_replicate_false] using ha⟩

theorem length_pws_rotPorts (c₁ : List Item) :
    (Cat.pws ws (rotPorts Cat ws c₁)).length = (Cat.pws ws (Cat.ports ws c₁)).length := by
  rcases hD : dualPorts (Cat.ports ws c₁) with _ | ⟨q, D⟩
  · have h0 : Cat.ports ws c₁ = [] := by simpa [dualPorts] using hD
    simp only [rotPorts, hD]
    rw [h0]
    simp [PlusCatalogue.pws, portWordAt_emptyAddr]
  · simp only [rotPorts, hD]
    rw [← hD, pws_dualPorts, Section14Record.length_dualWord]

/-- **The disc of the map of a rotated form** (`rotDisc`): its source is unmarked, the disc of the map of the form is
read on unmarked wires, and the pairing forces the prefix `z` of the marking of its target to be turned to its end. -/
theorem termBits_rotDisc (hL : Cat.WordsListed ws) {oR oL : Option (RotSide P)} (hR : SideLocal Cat oR)
    (hLo : SideLocal Cat oL) {c₁ c₂ : List Item} (hc : ∀ q ∈ rotPorts Cat ws c₁, q.1 < Cat.n1 ws)
    {dJ : Disc Letter (Piece P)} {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (Disc.term (plusKinds Cat ws) (rotDisc Cat ws oR oL c₁ c₂ dJ)) bs bt a) :
    bs = List.replicate ((sideSrc oR).length + (sideSrc oL).length) false ∧
      ∃ z t aJ, termBits Cat ws (Disc.term (plusKinds Cat ws) dJ)
          (List.replicate ((sideTgt oR).length + (sideTgt oL).length) false) t aJ ∧
        z.length = (Cat.pws ws (Cat.ports ws c₁)).length ∧ t ++ z = z ++ bt ∧
        (a = true → (aJ || z.any id || bt.any id) = true) := by
  have hY : Cat.Listed (Cat.pws ws (Cat.ports ws c₁)) := listed_pws Cat ws hL _
  simp only [rotDisc, Disc.term] at h
  obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := termBits_comp.mp h
  obtain ⟨m₀, aW, hW, hbs, ia1⟩ := termBits_incl hR hLo h1
  obtain ⟨U, t, aD, hA, hU, rfl, ia2, hne⟩ := termBits_rotWraps hL oR oL _ _ hc hW
  have hm₀ := hne (rotPorts_ne_nil Cat ws c₁)
  obtain ⟨mJ, aJ, hJ, hmJ, ia3⟩ := termBits_adj hR hLo hA
  obtain ⟨b₁, b₂, c₁', c₂', a₃, a₄, hm, rfl, hi, h3, rfl⟩ := termBits_tensor.mp h2
  obtain ⟨rfl, hb1, rfl⟩ := termBits_ident.mp hi
  simp only [List.length_nil, List.length_eq_zero_iff] at hb1
  subst hb1
  obtain ⟨d₁, d₂, e₁, e₂, a₅, a₆, rfl, rfl, hp, hr, rfl⟩ := termBits_tensor.mp h3
  rw [termBits_atom_of (by simp)] at hp
  obtain ⟨rfl, z, hz, rfl, rfl⟩ := bitRel_capPorts Cat ws portWordAt_emptyAddr _ _ _ _ hp
  obtain ⟨rfl, -, rfl⟩ := termBits_ident.mp hr
  have hzl : z.length = (Cat.pws ws (Cat.ports ws c₁)).length := by
    rw [hz]; exact congrArg List.length (pws_leafPorts (Cat := Cat) (ws := ws) _ hY)
  rw [length_pws_rotPorts] at hU
  simp only [List.nil_append, List.append_assoc] at hm
  obtain ⟨rfl, hm'⟩ := List.append_inj hm (by rw [List.length_reverse, hzl, hU])
  rw [List.reverse_reverse] at hm'
  have hJ' : termBits Cat ws (Disc.term (plusKinds Cat ws) dJ)
      (List.replicate ((sideTgt oR).length + (sideTgt oL).length) false) t aJ := hmJ hm₀ ▸ hJ
  refine ⟨hbs hm₀, z, t, aJ, hJ', hzl, by simpa using hm', fun ha => ?_⟩
  simp only [List.nil_append, List.any_append, List.any_reverse, List.any_nil, Bool.or_eq_true, Bool.false_or,
    Bool.or_self] at ha ia2 ⊢
  rcases ha with ha | ha
  · rcases ia2 (ia1 ha) with h' | h'
    · exact Or.inl (Or.inl (ia3 h'))
    · exact Or.inl (Or.inr h')
  · tauto

end RotDisc

/-! ## The sides of a rotation in the expansion -/

section OldSide

variable {Cat ws}

theorem bitRel_congr {c : CExpr P.R.signature} {bs bs' bt bt' : List Bool} {a a' : Bool}
    (h : BitRel (Cat.plusProgram ws) c bs bt a) (e1 : bs = bs') (e2 : bt = bt') (e3 : a = a') :
    BitRel (Cat.plusProgram ws) c bs' bt' a' := by
  subst e1 e2 e3; exact h

theorem length_portWordAt_leaf {x : Letter} (hx : x ∈ Cat.letters) (b : Bool) :
    (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws x, b)).length = 1 := by
  cases b <;> simp [portWordAt, Cat.word_leafAddr ws _ hx, WordNode.dualWord]

/-- **The transport table of a current past a port** passes the letters of the port and leaves the current unmarked
at both of its ends. -/
theorem bitRel_transTable (l : ℕ) {q : ℕ} (hq : q < Cat.n1 ws) (b : Bool) {M N : ℕ} (hM : (M, false) ∈ Cat.letters)
    (hN : (N, false) ∈ Cat.letters) {v : List Bool} (hv : v.length = (portWordAt (Cat.plusProgram ws) (q, b)).length) :
    BitRel (S := P.R.signature) (Cat.plusProgram ws) (.table l (Cat.transAddr ws q b (M, false) true, false)
      (Cat.transAddr ws q b (N, false) false, false)) (v ++ [false]) (false :: v) (v.any id) := by
  set W := Cat.plusProgram ws
  set m := (portWordAt W (q, b)).length with hmdef
  have hsrc : portWordAt W (Cat.transAddr ws q b (M, false) true, false) = portWordAt W (q, b) ++ [(M, false)] := by
    simp only [portWordAt, Bool.false_eq_true, ite_false, W, Cat.word_transAddr ws q hq b _ hM, ite_true,
      word_portNode (Cat := Cat) (ws := ws) hq]
  have htgt : portWordAt W (Cat.transAddr ws q b (N, false) false, false) = (N, false) :: portWordAt W (q, b) := by
    simp only [portWordAt, Bool.false_eq_true, ite_false, W, Cat.word_transAddr ws q hq b _ hN,
      word_portNode (Cat := Cat) (ws := ws) hq]
  have hnode := PlusCatalogue.node_transAddr (Cat := Cat) ws q hq b (M, false) hM
  have hleaf : (W.word (Cat.leafAddr ws (M, false))).length = 1 := by simp [W, Cat.word_leafAddr ws _ hM]
  have hcont : ∀ j, j ≤ m → tableCont W (Cat.transAddr ws q b (M, false) true, false) (m + 1) j = (j + m) % (m + 1) := by
    intro j _
    unfold tableCont
    simp only [Bool.false_eq_true, ite_false, W, hnode]
    rw [ite_eq_left_iff.mpr (fun h => absurd hleaf h), show j + (m + 1) - 1 = j + m by omega]
  have hlen : (portWordAt W (Cat.transAddr ws q b (M, false) true, false)).length = m + 1 := by
    rw [hsrc, List.length_append]; rfl
  have hlent : (portWordAt W (Cat.transAddr ws q b (N, false) false, false)).length = m + 1 := by
    rw [htgt, List.length_cons]
  have hpass : ∀ j, j < m + 1 → (plusPasses W l (Cat.transAddr ws q b (M, false) true, false)
      (Cat.transAddr ws q b (N, false) false, false) j ↔ 0 < j) := by
    intro j hj
    unfold plusPasses
    rw [hlen, hcont j (by omega)]
    constructor
    · exact fun h => h.1
    · intro h; refine ⟨h, ?_⟩
      rw [show j + m = (j - 1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hc0 : tableCont W (Cat.transAddr ws q b (M, false) true, false) (m + 1) 0 = m := by
    rw [hcont 0 (by omega)]; simp
  have hcj : ∀ j, 0 < j → j < m + 1 → tableCont W (Cat.transAddr ws q b (M, false) true, false) (m + 1) j = j - 1 := by
    intro j h0 hj
    rw [hcont j (by omega), show j + m = (j - 1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [BitRel, TableBits, hlen, hlent, IsMarker, Bool.false_and, Bool.false_eq_true, false_implies, true_and]
  refine ⟨⟨by simp [hv], by simp [hv], fun j hj => ⟨fun hpj => ?_, fun hpj => ?_⟩⟩, by simp⟩
  · have hj0 := (hpass j hj).mp hpj
    rw [hcj j hj0 hj, show j = (j - 1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by omega)]
    simp
  · have hj0 : j = 0 := by by_contra h; exact hpj ((hpass j hj).mpr (by omega))
    subst hj0
    rw [hc0]
    refine ⟨rfl, fun _ => ?_⟩
    rw [List.getElem?_append_right (by omega)]; simp [hv]

/-- **The transport of a current past one port with its reader**: the letters of the port pass, the current is
unmarked. -/
theorem bitRel_transRead (l : ℕ) {a : ℕ × Bool} (ha : a.1 < Cat.n1 ws) {M N : ℕ} (hM : (M, false) ∈ Cat.letters)
    (hN : (N, false) ∈ Cat.letters) (r : _) {v : List Bool}
    (hv : v.length = (portWordAt (Cat.plusProgram ws) a).length) :
    BitRel (S := P.R.signature) (Cat.plusProgram ws) (.comp (.table l (Cat.transAddr ws a.1 a.2 (M, false) true, false)
      (Cat.transAddr ws a.1 a.2 (N, false) false, false)) (.tensor (.read r) (.identity a)))
      (v ++ [false]) (false :: v) (v.any id) :=
  ⟨false :: v, v.any id, v.any id, bitRel_transTable l ha a.2 hM hN hv,
    ⟨[false], v, [false], v, false, v.any id, rfl, rfl, ⟨rfl, rfl, by simp⟩, bitRel_identity_any Cat ws hv, by simp⟩,
    by simp⟩

/-- **The transport of a current past a list of ports**: the letters of the ports pass, the current is unmarked. -/
theorem bitRel_transF (hcl : Cat.BankClosed) : ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ q ∈ D, q.1 < Cat.n1 ws) →
    Cat.bank M → ∀ v : List Bool, v.length = (Cat.pws ws D).length →
      BitRel (Cat.plusProgram ws) (Cat.transF ws D M) (v ++ [false]) (false :: v) (v.any id)
  | [], M, _, hM, v, hv => by
      have : v = [] := List.length_eq_zero_iff.mp (by simpa [PlusCatalogue.pws] using hv)
      subst this
      exact ⟨rfl, by rw [length_portWordAt_leaf (hcl [] M hM).2]; rfl, by simp⟩
  | [a], M, hD, hM, v, hv => by
      have hN := (hcl [] _ (hcl (portWordAt (Cat.plusProgram ws) a) M hM).1).2
      exact bitRel_transRead Cat.transLabel (hD a (by simp)) (hcl [] M hM).2 hN _ (by simpa [PlusCatalogue.pws] using hv)
  | a :: b :: L, M, hD, hM, v, hv => by
      set n₁ := (portWordAt (Cat.plusProgram ws) a).length with hn₁
      have hL : ∀ q ∈ b :: L, q.1 < Cat.n1 ws := fun q hq => hD q (List.mem_cons_of_mem _ hq)
      have hv' : v.length = n₁ + (Cat.pws ws (b :: L)).length := by
        rw [hv]; simp [PlusCatalogue.pws, n₁]
      have e1 : (v.take n₁).length = n₁ := by simp; omega
      have e2 : (v.drop n₁).length = (Cat.pws ws (b :: L)).length := by simp; omega
      have ih := bitRel_transF hcl (b :: L) M hL hM (v.drop n₁) e2
      have hbk := Cat.bank_trF (ws := ws) hcl (b :: L) M hM
      have hN := (hcl [] _ (hcl (portWordAt (Cat.plusProgram ws) a) _ hbk).1).2
      have tb := bitRel_transRead Cat.transLabel (hD a (by simp)) (hcl [] _ hbk).2 hN
        (P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) a) (Cat.trF ws (b :: L) M), false)) e1
      refine ⟨v.take n₁ ++ (false :: v.drop n₁), (v.take n₁).any id || (v.drop n₁).any id,
        (v.take n₁).any id || (v.drop n₁).any id, ?_, ?_, ?_⟩
      · exact ⟨v.take n₁, v.drop n₁ ++ [false], v.take n₁, false :: v.drop n₁, _, _,
          by rw [← List.append_assoc, List.take_append_drop], rfl, bitRel_identity_any Cat ws e1, ih, rfl⟩
      · exact ⟨v.take n₁ ++ [false], v.drop n₁, false :: v.take n₁, v.drop n₁, _, _, by simp,
          by simp, tb, bitRel_idPorts_of Cat ws portWordAt_emptyAddr (b :: L) _ e2, rfl⟩
      · rw [Bool.or_self, ← List.any_append, List.take_append_drop]

/-- **A side bent round a transport** (`β` at a wire spelled as a dual current): the wire unmarked at both ends, the
letters of the ports passing. -/
theorem bitRel_bentSide {A B C E : ℕ × Bool} (D : List (ℕ × Bool)) (T : CExpr P.R.signature)
    (hA : (portWordAt (Cat.plusProgram ws) A).length = 1) (hB : (portWordAt (Cat.plusProgram ws) B).length = 1)
    (hC : (portWordAt (Cat.plusProgram ws) C).length = 1) (hE : (portWordAt (Cat.plusProgram ws) E).length = 1)
    {v : List Bool} (hv : v.length = (Cat.pws ws D).length)
    (hT : BitRel (Cat.plusProgram ws) T (v ++ [false]) (false :: v) (v.any id)) :
    BitRel (Cat.plusProgram ws) (.comp (.tensor (.identity A) (.tensor (Cat.idPorts ws D) (.cup B)))
      (.comp (.tensor (.identity A) (.tensor T (.identity C)))
        (.tensor (.cap E) (.tensor (Cat.idPorts ws D) (.identity C))))) ([false] ++ v) (v ++ [false]) (v.any id) := by
  have hemp := portWordAt_emptyAddr (Cat := Cat) (ws := ws)
  have iA := bitRel_identity_any Cat ws (q := A) (v := [false]) (by rw [hA]; rfl)
  have iC := bitRel_identity_any Cat ws (q := C) (v := [false]) (by rw [hC]; rfl)
  have iD := bitRel_idPorts_of Cat ws hemp D v hv
  have s1 := bitRel_tensor iA (bitRel_tensor iD (bitRel_cup_any Cat ws (q := B) (v := [false]) (by rw [hB]; rfl)))
  have s2 := bitRel_tensor iA (bitRel_tensor hT iC)
  have kE : BitRel (Cat.plusProgram ws) (S := P.R.signature) (.cap E) ([false].reverse ++ [false]) [] false :=
    ⟨rfl, ⟨[false], by rw [hE]; rfl, rfl⟩, by simp⟩
  have s3 := bitRel_tensor kE (bitRel_tensor iD iC)
  have c := bitRel_comp s1 (bitRel_comp (bitRel_congr s2 (by simp) rfl rfl) (bitRel_congr s3 (by simp) rfl rfl))
  exact bitRel_congr c (by simp) (by simp) (by simp)

theorem itemsWord_mapWire_rot (l : Word) : itemsWord ws (l.map Item.wire) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [itemsWord, List.map_cons, List.flatMap_cons, Item.word] at ih ⊢; rw [ih]; rfl

end OldSide

/-- **A side of a rotation** (`Record.RotSide`): the identity of the string of a node `p` of the program with `k = |p|`
letters, or the inverse map `β` of it past a wire, at the items `legs t` and the expansion `oenv t` of the node `t`,
the string of `p` being that of the dual of the first `k` letters of the target of the map `j` of the form. -/
def SideNode (oleg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) (oenv : ℕ → Option (CExpr P.R.signature)) (j k t : ℕ) : Prop :=
  ∃ p, p < ws.length ∧ (ws.word p).length = k ∧
    ((legs t = some ([.node p false], [.node p false]) ∧ oenv t = some (.identity (Cat.flatAddr ws p, false))) ∨
      ∃ w, (K.transport (ws.word p) w true).src = [K.wire w] ++ ws.word p ∧
        legs t = some (kitItems ws p false (K.transport (ws.word p) w true).src,
          kitItems ws p true (K.transport (ws.word p) w true).tgt) ∧
        oenv t = Cat.nodePlus ws oleg K legs oenv t (.transport p w true) ∧
        ∀ lJ cJ, legs j = some lJ → splitItems ws k lJ.2 = some cJ →
          WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)) = Cat.flatW (ws.word p))

theorem pws_leafMap : ∀ l : Word, (∀ q ∈ l, q ∈ Cat.letters) →
    Cat.pws ws (l.map fun q => (Cat.leafAddr ws q, false)) = l
  | [], _ => rfl
  | q :: l, h => by
      have ih := pws_leafMap l (fun x hx => h x (by simp [hx]))
      simp only [PlusCatalogue.pws, List.map_cons, List.flatMap_cons] at ih ⊢
      rw [ih]
      simp [portWordAt, Cat.word_leafAddr ws _ (h q (by simp))]

theorem pws_wire {c : Letter} (h : ∀ q ∈ Cat.wl c, q ∈ Cat.letters) :
    Cat.pws ws (Cat.ports ws [Item.wire c]) = Cat.wl c := by
  simp only [PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact pws_leafMap Cat ws _ h

theorem sideLocal_of_spec {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : SideSpec Cat ws leg K i ji ja Yf uS uT o) : SideLocal Cat o := by
  cases o with
  | none => trivial
  | some sp =>
      obtain ⟨a, b, N, x, y, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem rotPorts_lt_of {c₁ : List Item} (h : c₁.all (itemIsNode ws) = true) :
    ∀ q ∈ rotPorts Cat ws c₁, q.1 < Cat.n1 ws := by
  intro q hq
  rcases hD0 : dualPorts (Cat.ports ws c₁) with _ | ⟨q0, D0⟩
  · simp only [rotPorts, hD0, List.mem_singleton] at hq; subst hq
    simp only [PlusCatalogue.emptyAddr, PlusCatalogue.n1]; omega
  · simp only [rotPorts, hD0] at hq
    rw [← hD0] at hq
    simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
    obtain ⟨p', hp', rfl⟩ := hq
    exact ports_lt_of_nodes (Cat := Cat) h p' hp'

/-- **A side of a rotation in the expansion passes the marking of the ports `Y^∨`** with its wires unmarked: the
identity of the ports, the transport of the current past them bent round them, or the expansion of the side itself
where the rotation turns no letter. -/
theorem side_bits {dimE : ℕ → ℕ} (F : KitAtTransFold Cat dimE) {j k t : ℕ}
    (hs : SideNode Cat ws oleg K legs oenv j k t)
    {lt cS cT : List Item × List Item} (hlt : legs t = some lt)
    (hcS : splitItems ws ((itemsWord ws lt.1).length - k) lt.1 = some cS) (hcT : splitItems ws k lt.2 = some cT)
    {lJ cJ : List Item × List Item} (hlJ : legs j = some lJ) (hcJ : splitItems ws k lJ.2 = some cJ)
    (hok : cJ.1.all (itemIsNode ws) = true) {ji ja : ℕ} {o : Option (RotSide P)}
    (hspec : SideSpec Cat ws leg K i ji ja (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cS.1)
      (itemsWord ws cT.2) o) :
    ∃ x, oenv t = some x ∧ (Cat.pws ws (Cat.ports ws cS.1)).length = (sideSrc o).length ∧
      (Cat.pws ws (Cat.ports ws cT.2)).length = (sideTgt o).length ∧
      ∀ v : List Bool, v.length = (Cat.pws ws (dualPorts (Cat.ports ws cJ.1))).length →
        BitRel (Cat.plusProgram ws) (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cS.1 cT.2 x)
          (List.replicate (sideSrc o).length false ++ v) (v ++ List.replicate (sideTgt o).length false) (v.any id) := by
  have hemp := portWordAt_emptyAddr (Cat := Cat) (ws := ws)
  have hcl : Cat.BankClosed := fun Y M h => ⟨F.bank_trW Y M h, F.bank_letters M h⟩
  have hk0 : k = 0 → cJ.1 = [] := by
    rintro rfl; rw [splitItems_zero] at hcJ; cases hcJ; rfl
  set D := dualPorts (Cat.ports ws cJ.1) with hD
  have hDlt : ∀ q ∈ D, q.1 < Cat.n1 ws := by
    intro q hq
    simp only [hD, dualPorts, List.mem_map, List.mem_reverse] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact ports_lt_of_nodes (Cat := Cat) hok q' hq'
  have hD0 : k = 0 → D = [] := fun h0 => by rw [hD, hk0 h0]; rfl
  obtain ⟨p, hp, hk, hside⟩ := hs
  have hfp : portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, false) = Cat.flatW (ws.word p) := by
    simp [portWordAt, Cat.word_flatAddr ws p hp, PlusCatalogue.flatW]
  have hflat0 : k = 0 → Cat.flatW (ws.word p) = [] := fun h0 => by
    rw [List.length_eq_zero_iff.mp (hk.trans h0)]; rfl
  rcases hside with ⟨hl, hx⟩ | ⟨w, hsrc, hl, hx, hYw⟩
  · -- the identity of the string of `p`
    rw [hl] at hlt; cases hlt
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, hk, Nat.sub_self,
      splitItems_zero] at hcS
    cases hcS
    have ho : o = none := by
      cases o with
      | none => rfl
      | some sp =>
          obtain ⟨a, -, -, -, -, huS, -⟩ := hspec
          simp [itemsWord] at huS
    subst ho
    by_cases hk0' : k = 0
    · subst hk0'
      rw [splitItems_zero] at hcT
      cases hcT
      refine ⟨_, hx, by simp [PlusCatalogue.ports, PlusCatalogue.pws, sideSrc], ?_, fun v hv => ?_⟩
      · simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, PlusCatalogue.pws, sideTgt, hfp, hflat0 rfl]
      · have hv0 : v = [] := List.length_eq_zero_iff.mp (by rw [hv, hD0 rfl]; rfl)
        subst hv0
        refine ⟨rfl, ?_, by simp⟩
        rw [hfp, hflat0 rfl]; rfl
    · have hcT' : cT = ([Item.node p false], []) := by
        simp only [splitItems, hk0', ↓reduceIte, Item.word, hk, le_refl, Nat.sub_self, Option.map_some] at hcT
        exact (Option.some.inj hcT).symm
      subst hcT'
      refine ⟨_, hx, by simp [PlusCatalogue.ports, PlusCatalogue.pws, sideSrc],
        by simp [PlusCatalogue.ports, PlusCatalogue.pws, sideTgt], fun v hv => ?_⟩
      simp only [PlusCatalogue.sideE, PlusCatalogue.sideCore, ite_true, sideSrc, sideTgt, List.length_nil,
        List.replicate_zero, List.nil_append, List.append_nil]
      exact bitRel_idPorts_of Cat ws hemp D v hv
  · -- the inverse map `β` of the string of `p` past the wire `w`
    rw [hl] at hlt; cases hlt
    have hS1 : kitItems ws p false (K.transport (ws.word p) w true).src = [Item.wire (K.wire w), Item.node p false] := by
      rw [hsrc]; simp [kitItems]
    simp only [hS1, itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, hk, List.length_cons,
      List.singleton_append, Nat.add_sub_cancel_left, splitItems, one_ne_zero, ↓reduceIte, List.length_singleton,
      le_refl, Nat.sub_self, splitItems_zero, Option.map_some] at hcS
    cases hcS
    cases o with
    | none =>
        obtain ⟨huS, -⟩ := hspec
        simp [itemsWord, Item.word] at huS
    | some sp =>
    obtain ⟨a, b, N, xi, yi, huS, huT, -, -, ha, hbank, htr, hb, hxi, hyi, rfl⟩ := hspec
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, List.cons.injEq,
      and_true] at huS
    subst huS
    have hYf := hYw lJ cJ hlJ hcJ
    have hisS : (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome := by
      simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hxi
      obtain ⟨kk, hkk, -⟩ := hxi
      rw [hkk]; rfl
    have hNt : (N, true) ∈ Cat.letters := Cat.wl_listed _ _ (by rw [ha]; simp)
    have hNf : (N, false) ∈ Cat.letters := Cat.letters_dual _ hNt
    set M := Cat.trW (WordNode.dualWord (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))) N with hMdef
    have hMf : (M, false) ∈ Cat.letters := F.bank_letters M hbank
    have hMt : (M, true) ∈ Cat.letters := Cat.letters_dual _ hMf
    have hbl : ∀ q ∈ Cat.wl b, q ∈ Cat.letters := fun q hq => Cat.wl_listed b q hq
    have hsrcLen : (Cat.pws ws (Cat.ports ws [Item.wire (K.wire w)])).length = (sideSrc (some
        ⟨Cat.side (K.wire w), ⟨.local, xi, Cat.wl (K.wire w), colourPair Cat (Cat.side (K.wire w))⟩,
          ⟨.local, yi, colourPair Cat (Cat.side (K.wire w)), Cat.wl b⟩⟩)).length := by
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, PlusCatalogue.pws, sideSrc, ha, portWordAt,
        Cat.word_leafAddr ws _ hNt]
    -- the expansion of the side
    have hxe : oenv t = some (.comp (.tensor (.identity (Cat.leafAddr ws (N, true), false))
          (.tensor (.identity (Cat.flatAddr ws p, false)) (.cup (Cat.leafAddr ws (M, false), false))))
        (.comp (.tensor (.identity (Cat.leafAddr ws (N, true), false)) (.tensor
            (.comp (.table Cat.transLabel (Cat.transAddr ws (Cat.flatAddr ws p) false (M, false) true, false)
                (Cat.transAddr ws (Cat.flatAddr ws p) false (N, false) false, false))
              (.tensor (.read (P.X.letterOf (N, false))) (.identity (Cat.flatAddr ws p, false))))
            (.identity (Cat.leafAddr ws (M, true), false))))
          (.tensor (.cap (Cat.leafAddr ws (N, false), false))
            (.tensor (.identity (Cat.flatAddr ws p, false)) (.identity (Cat.leafAddr ws (M, true), false)))))) := by
      rw [hx]
      simp only [PlusCatalogue.nodePlus, ha]
      rw [if_pos ⟨trivial, hisS, by rw [← hYf]; exact hbank, by rw [← hYf]; exact htr⟩]
      simp only [hMdef, hYf]
    have hT1 : kitItems ws p true (K.transport (ws.word p) w true).tgt =
        Item.node p false :: ((K.transport (ws.word p) w true).tgt.drop k).map Item.wire := by
      simp [kitItems, hk]
    rw [hT1] at hcT
    have hbL : (Cat.wl b).length = 1 := by rw [hb]; rfl
    have hwb := pws_wire Cat ws hbl
    by_cases hk0' : k = 0
    · subst hk0'
      rw [splitItems_zero] at hcT
      cases hcT
      have hw0 : ws.word p = [] := List.length_eq_zero_iff.mp hk
      have e : ∀ L : List Item, itemsWord ws (Item.node p false :: L) = itemsWord ws L := fun L => by
        simp [itemsWord, Item.word, hw0]
      rw [e, itemsWord_mapWire_rot] at huT
      rw [huT]
      refine ⟨_, hxe, hsrcLen, ?_, fun v hv => ?_⟩
      · dsimp only
        simp only [List.map_cons, List.map_nil]
        rw [show Cat.ports ws [Item.node p false, Item.wire b] = Cat.ports ws [Item.node p false] ++
          Cat.ports ws [Item.wire b] from rfl]
        simp only [PlusCatalogue.pws, List.flatMap_append, List.length_append] at hwb ⊢
        rw [hwb]
        simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, hfp, hflat0 rfl, sideTgt]
      · have hv0 : v = [] := List.length_eq_zero_iff.mp (by rw [hv, hD0 rfl]; rfl)
        subst hv0
        simp only [PlusCatalogue.sideE, PlusCatalogue.sideCore, ite_true, List.map_cons, List.map_nil]
        have hT := bitRel_transRead (Cat := Cat) (ws := ws) Cat.transLabel (a := (Cat.flatAddr ws p, false))
          (flatAddr_lt_n1_of Cat ws hp) hMf hNf (P.X.letterOf (N, false)) (v := [])
          (by rw [hfp, hflat0 rfl]; rfl)
        have hB := bitRel_bentSide (Cat := Cat) (ws := ws) (A := (Cat.leafAddr ws (N, true), false))
          (B := (Cat.leafAddr ws (M, false), false)) (C := (Cat.leafAddr ws (M, true), false))
          (E := (Cat.leafAddr ws (N, false), false)) [(Cat.flatAddr ws p, false)] _
          (length_portWordAt_leaf hNt false) (length_portWordAt_leaf hMf false) (length_portWordAt_leaf hMt false)
          (length_portWordAt_leaf hNf false) (by simp [PlusCatalogue.pws, hfp, hflat0 rfl]) hT
        exact bitRel_congr hB (by simp [sideSrc, ha]) (by simp [sideTgt, hbL]) rfl
    · simp only [splitItems, hk0', ↓reduceIte, Item.word, hk, le_refl, Nat.sub_self, splitItems_zero,
        Option.map_some] at hcT
      cases hcT
      rw [itemsWord_mapWire_rot] at huT
      rw [huT]
      refine ⟨_, hxe, hsrcLen, by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hwb]; rfl,
        fun v hv => ?_⟩
      have hpw : Cat.portsWord ws D = WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)) := by
        show Cat.pws ws D = _
        rw [hD, pws_dualPorts]
      have htrF : ∀ M', Cat.trF ws D M' = Cat.trW (Cat.portsWord ws D) M' := fun M' =>
        trF_pws F.trW_nil F.trW_append D M'
      have hcond : (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome ∧
          Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
          Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
          Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)] := by
        rw [htrF, hpw]; exact ⟨hisS, hbank, htr, hb⟩
      simp only [PlusCatalogue.sideE, PlusCatalogue.sideCore, ite_true, ha, List.map_cons, List.map_nil]
      rw [if_pos hcond]
      have hbM : Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) := hcond.2.1
      have hMf' := F.bank_letters _ hbM
      have hT := bitRel_transF hcl D _ hDlt hbM v hv
      have hB := bitRel_bentSide (Cat := Cat) (ws := ws) (A := (Cat.leafAddr ws (N, true), false))
        (B := (Cat.leafAddr ws (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, false), false))
        (C := (Cat.leafAddr ws (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true), false))
        (E := (Cat.leafAddr ws (N, false), false)) D _
        (length_portWordAt_leaf hNt false) (length_portWordAt_leaf hMf' false)
        (length_portWordAt_leaf (Cat.letters_dual _ hMf') false) (length_portWordAt_leaf hNf false) hv hT
      exact bitRel_congr hB (by simp [sideSrc, ha]) (by simp [sideTgt, hbL]) rfl

/-- **The map of a rotated form** (Section 14.10, 'The map of a form'): its disc marks wires as its expansion does.
The inclusions and the adjoints are unmarked, so the sides of the disc carry no marked wire; the wraps and the pairing
turn the marking `z` of the first letters of the target of the map of the form to its end. On the expansion the cup
of `Y^∨` carries the reverse of `z`, each side passes it with its wire unmarked (`side_bits`), and the cap of `Y`
closes it. The sides are those of `Record.RotSide` (`SideNode`), and the expansion of the map of the form has the
target of its items (`hlen`). -/
theorem nodeBitsIncl_rotMap {dimE : ℕ → ℕ} (F : KitAtTransFold Cat dimE) (hL : Cat.WordsListed ws) (tR tL j k : ℕ)
    (hJ : NodeBitsIncl Cat ws (env j) (oenv j))
    (hlen : ∀ xJ lJ, oenv j = some xJ → legs j = some lJ →
      (runTgt (Cat.plusProgram ws) xJ 0).length = (Cat.pws ws (Cat.ports ws lJ.2)).length)
    (hsR : SideNode Cat ws oleg K legs oenv j k tR) (hsL : SideNode Cat ws oleg K legs oenv j k tL) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.rotMap tR tL j k))
      (Cat.nodePlus ws oleg K legs oenv i (.rotMap tR tL j k)) := by
  have hemp := portWordAt_emptyAddr (Cat := Cat) (ws := ws)
  simp only [nodeParts]
  split
  · rename_i Δ hΔ
    obtain ⟨dJ, lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, hd, hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hn, sR, sL,
      rfl⟩ := rotMapDisc_eq_some Cat ws leg hΔ
    obtain ⟨xJ, hxJ, hincJ⟩ := hJ.1 dJ hd
    obtain ⟨xR, hxR, lsR, ltR, bR⟩ := side_bits Cat ws leg oleg K legs oenv i F hsR hlR hcR hcRt hlJ hcJ hn sR
    obtain ⟨xL, hxL, lsL, ltL, bL⟩ := side_bits Cat ws leg oleg K legs oenv i F hsL hlL hcL hcLt hlJ hcJ hn sL
    have e : Cat.nodePlus ws oleg K legs oenv i (.rotMap tR tL j k) = some
        (.comp (.tensor (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1))) (Cat.cupPorts ws (dualPorts (Cat.ports ws cJ.1))))
          (.comp (.tensor (.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
                  (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cL.1 cLt.2 xL))
                (.tensor (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) true cR.1 cRt.2 xR)
                  (Cat.idPorts ws (Cat.ports ws cLt.2)))) (Cat.idPorts ws (Cat.ports ws cJ.1)))
            (.comp (.tensor (Cat.idPorts ws (dualPorts (Cat.ports ws cJ.1)))
                (.tensor xJ (Cat.idPorts ws (Cat.ports ws cJ.1))))
              (.tensor (Cat.capPorts ws (Cat.ports ws cJ.1))
                (Cat.idPorts ws (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1)))))) := by
      simp [PlusCatalogue.nodePlus, hxR, hxL, hxJ, hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hn]
    rw [e]
    refine nodeBitsIncl_discParts Cat ws fun bs bt act h => ?_
    obtain ⟨rfl, z, t, aJ, hJt, hz, htz, ia⟩ := termBits_rotDisc hL (sideLocal_of_spec Cat ws leg sR)
      (sideLocal_of_spec Cat ws leg sL) (rotPorts_lt_of Cat ws hn) h
    obtain ⟨aJ', rJ, iJ⟩ := hincJ _ _ _ hJt
    have hQl : (Cat.pws ws (dualPorts (Cat.ports ws cJ.1))).length = (Cat.pws ws (Cat.ports ws cJ.1)).length := by
      rw [pws_dualPorts, Section14Record.length_dualWord]
    have hzr : z.reverse.length = (Cat.pws ws (dualPorts (Cat.ports ws cJ.1))).length := by
      rw [List.length_reverse, hz, hQl]
    have ht : t.length = (Cat.pws ws (Cat.ports ws cJ.1)).length + (Cat.pws ws (Cat.ports ws cJ.2)).length := by
      rw [(bitRel_length xJ rJ 0).2, hlen xJ lJ hxJ hlJ, (splitItems_spec ws k lJ.2 cJ hcJ).1]
      simp [PlusCatalogue.ports, PlusCatalogue.pws]
    have hbt : bt.length = ((Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1).flatMap (portWordAt (Cat.plusProgram ws))).length := by
      have := congrArg List.length htz
      simp only [List.length_append] at this
      simp only [List.flatMap_append, List.length_append]
      change bt.length = (Cat.pws ws (Cat.ports ws cJ.2)).length + (Cat.pws ws (Cat.ports ws cJ.1)).length
      omega
    have h1 : (List.replicate (sideSrc oR).length false ++ List.replicate (sideSrc oL).length false).length =
        ((Cat.ports ws (cR.1 ++ cL.1)).flatMap (portWordAt (Cat.plusProgram ws))).length := by
      have e2 : (Cat.ports ws (cR.1 ++ cL.1)).flatMap (portWordAt (Cat.plusProgram ws)) =
          Cat.pws ws (Cat.ports ws cR.1) ++ Cat.pws ws (Cat.ports ws cL.1) := by
        simp [PlusCatalogue.ports, PlusCatalogue.pws]
      rw [e2, List.length_append, List.length_append, lsR, lsL, List.length_replicate, List.length_replicate]
    have s1 := bitRel_tensor (bitRel_idPorts_of Cat ws hemp _ _ h1)
      (bitRel_cupPorts_of Cat ws hemp (dualPorts (Cat.ports ws cJ.1)) z.reverse hzr)
    have g1 := bitRel_tensor (bitRel_idPorts_of Cat ws hemp (Cat.ports ws cR.1)
      (List.replicate (sideSrc oR).length false) (by rw [List.length_replicate]; exact lsR.symm)) (bL z.reverse hzr)
    have g2 := bitRel_tensor (bR z.reverse hzr) (bitRel_idPorts_of Cat ws hemp (Cat.ports ws cLt.2)
      (List.replicate (sideTgt oL).length false) (by rw [List.length_replicate]; exact ltL.symm))
    have gG := bitRel_comp g1 (bitRel_congr g2 (by simp) rfl rfl)
    have s2 := bitRel_tensor gG (bitRel_idPorts_of Cat ws hemp (Cat.ports ws cJ.1) z hz)
    have s3 := bitRel_tensor (bitRel_idPorts_of Cat ws hemp (dualPorts (Cat.ports ws cJ.1)) z.reverse hzr)
      (bitRel_tensor rJ (bitRel_idPorts_of Cat ws hemp (Cat.ports ws cJ.1) z hz))
    have s4 := bitRel_tensor (bitRel_capPorts_of Cat ws hemp (Cat.ports ws cJ.1) z hz)
      (bitRel_idPorts_of Cat ws hemp (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1) bt hbt)
    have c := bitRel_comp s1 (bitRel_comp (bitRel_congr s2 (by simp only [List.reverse_reverse, List.append_assoc]) rfl rfl)
      (bitRel_comp (bitRel_congr s3 (by rw [List.replicate_add]; simp only [List.append_assoc]) rfl rfl)
        (bitRel_congr s4 (by rw [List.append_assoc, htz]) rfl rfl)))
    refine ⟨_, bitRel_congr c (by rw [List.replicate_add, List.append_nil]) (by simp) rfl, fun ha => ?_⟩
    have h0 := ia ha
    simp only [Bool.or_eq_true, List.any_append, List.any_reverse, any_replicate_false, Bool.false_or,
      Bool.or_false, List.any_nil] at h0 iJ ⊢
    tauto
  · exact nodeBitsIncl_none Cat ws _

end SymPlGH.Paper.Section14Composite
