module

public import SymPlGH.Even.Direct.Route.RouteTyped
public import SymPlGH.Even.Direct.FreshBase
public import SymPlGH.Even.Direct.Skeleton
public import SymPlGH.Even.Direct.LiveMap
public import SymPlGH.Even.Direct.MacroSize

/-!
# The invariant of the replay at its prefixes: typing, the counts and the size

Lemma 14.23 (the count), Lemma 14.34 (the
coupons at their listed types), Lemma 14.34 (the polynomial bound on the program).

The program produced along the replay is bounded by global counts (Lemma 14.23): at most two decoder leaves are born per
move, every move adds a number of physical nodes linear in the size `n` of the input and the number of leaves, nodes
and ports at most quadratic in `n` and the physical graph (the sweep of a black bigon passes every leaf of one shore
over the rest of its interval, at a cost linear in the physical nodes of the rest), and a number of objects, word
nodes and events at most cubic in `n` and the physical graph (a fusion rotates the row of its disk up to the length
of the row). The invariant `ReplayBounds` states these counts at the half step `h` of the replay (`h = 2·clock` after
the retirement of a move, `2·clock + 1` after its core): the decoder nodes `nD`, the physical nodes `nP`, the macro
size, the measure `μ` (objects of the state, word program and ledger bits) and the name bound `nB`, each against the
seed. A step whose growth is bounded as in Lemma 14.23 (`MoveGrowth`) keeps it
(`ReplayBounds.step`). The numbers written
in a state are below a bound of the run that grows with the half step (`ReplayTable.numberMax`: the names of
`ReplayBounds.names` and two to the measure of `ReplayBounds.size`), so a step bounds only the numbers it writes.
With the route typing of the state and the anchoring of its positions this is the invariant `ReplayGood` of the
replay prefixes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The number of decoder nodes of a drawing (one per fringe leaf, graft and detached root). -/
def ReplayTable.decoderNodeCount (m : Macro) : ℕ :=
  (m.2.2.filter fun v => match v.1 with
    | .inl l => (T.decoders false).contains l || (T.decoders true).contains l
    | .inr _ => false).length

/-- The number of physical nodes of a drawing (the physical graph of Lemma 14.23). -/
def ReplayTable.physNodeCount (m : Macro) : ℕ :=
  (m.2.2.filter fun v => match v.1 with
    | .inl l => T.physicalLabel l
    | .inr _ => false).length

/-- The number of constructors of a recipe. -/
def Expr.nodeCount : Expr → ℕ
  | .coupon _ _ _ => 1
  | .identity _ => 1
  | .cup _ => 1
  | .cap _ => 1
  | .comp f g => f.nodeCount + g.nodeCount + 1
  | .tensor f g => f.nodeCount + g.nodeCount + 1

/-- The size of the recipe of a node: its constructors for an owner, zero for a coupon. -/
def MacroVertex.recipeCount (v : MacroVertex) : ℕ :=
  match v.1 with
  | .inl _ => 0
  | .inr r => r.nodeCount

/-- The number of objects of a replay state: word nodes, ribbons, nodes with their ports and the constructors of
their recipes, events with their intervals, strand intervals and the constructors of the probes. The nesting record
has one entry per component, at most one per port (`ReplayGood.nested`), so it is not counted separately. -/
def MacroState.objectCount (m : MacroState) : ℕ :=
  m.1.1.length + m.1.2.1.length + m.1.2.2.length + (m.1.2.2.map MacroVertex.recipeCount).sum +
    (m.1.2.2.map fun v => v.2.length).sum +
    m.wiring.length + (m.wiring.map fun ev => ev.2.length).sum + m.strands.length +
    m.probes.length + (m.probes.map Expr.nodeCount).sum

/-- Every number of a recipe is at most `B`. -/
def Expr.NumbersBelow (B : ℕ) (e : Expr) : Prop :=
  ∀ t ∈ e.serialize, t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2.1 ≤ B ∧ t.2.2.2 ≤ B

/-- **Every number written in a replay state is at most `B`**: the codes of the word nodes, the names and addresses
of the ribbons, the labels, recipes and port names of the nodes, the kinds and intervals of the events, the strand
starts, the probes and the nesting entries. -/
def MacroState.NumbersBelow (B : ℕ) (m : MacroState) : Prop :=
  (∀ nd ∈ m.1.1, (wordNodeCode nd).1 ≤ B ∧ (wordNodeCode nd).2.1 ≤ B ∧ (wordNodeCode nd).2.2 ≤ B) ∧
  (∀ r ∈ m.1.2.1, r.1 ≤ B ∧ r.2 ≤ B) ∧
  (∀ v ∈ m.1.2.2, (∀ l, v.1 = .inl l → l ≤ B) ∧ (∀ e, v.1 = .inr e → e.NumbersBelow B) ∧ ∀ p ∈ v.2, p.1 ≤ B) ∧
  (∀ ev ∈ m.wiring, ev.1 ≤ B ∧ ∀ iv ∈ ev.2, iv.1 ≤ B ∧ iv.2.1 ≤ B ∧ iv.2.2 ≤ B) ∧
  (∀ st ∈ m.strands, st.1 ≤ B ∧ st.2 ≤ B) ∧
  (∀ e ∈ m.probes, e.NumbersBelow B) ∧
  (∀ ne ∈ m.nesting, ne.1 ≤ B ∧ ∀ p, ne.2 = some p → p.1 ≤ B ∧ p.2 ≤ B)

/-- A state with its numbers below `B` has them below every larger bound. -/
theorem MacroState.NumbersBelow.mono {B B' : ℕ} {m : MacroState} (hB : B ≤ B') (h : m.NumbersBelow B) :
    m.NumbersBelow B' := by
  obtain ⟨hw,hr,hv,he,hs,hp,hn⟩ := h
  have ex : ∀ e : Expr, e.NumbersBelow B → e.NumbersBelow B' := fun e h' t ht =>
    ⟨(h' t ht).1.trans hB,(h' t ht).2.1.trans hB,(h' t ht).2.2.1.trans hB,(h' t ht).2.2.2.trans hB⟩
  refine ⟨fun nd hnd => ⟨(hw nd hnd).1.trans hB,(hw nd hnd).2.1.trans hB,(hw nd hnd).2.2.trans hB⟩,
    fun r hr' => ⟨(hr r hr').1.trans hB,(hr r hr').2.trans hB⟩,
    fun v hv' => ⟨fun l hl => ((hv v hv').1 l hl).trans hB,fun e he' => ex e ((hv v hv').2.1 e he'),
      fun p hp' => ((hv v hv').2.2 p hp').trans hB⟩,
    fun ev hev => ⟨(he ev hev).1.trans hB,fun iv hiv => ⟨((he ev hev).2 iv hiv).1.trans hB,
      ((he ev hev).2 iv hiv).2.1.trans hB,((he ev hev).2 iv hiv).2.2.trans hB⟩⟩,
    fun st hst => ⟨(hs st hst).1.trans hB,(hs st hst).2.trans hB⟩,
    fun e he' => ex e (hp e he'),
    fun ne hne => ⟨(hn ne hne).1.trans hB,fun p hp' => ⟨((hn ne hne).2 p hp').1.trans hB,
      ((hn ne hne).2 p hp').2.trans hB⟩⟩⟩

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The measure of a state of the replay: its objects and the bits of its ledger. -/
def stateMeasure (s : DirectState MacroState G k) : ℕ :=
  s.1.objectCount + (scalarLedgerBits G k).size s.2

/-- **The growth of one step of the replay** (Lemma 14.23): at most two decoders are born, the physical nodes grow
linearly in `n` and the decoders, the macro size (the nodes and the ports of the drawing) by a square of `n`, the
physical nodes and the decoders (the sweep of a black bigon passes every leaf of one shore over the rest of its
interval), the measure by a cube of these and of the macro size (a fusion rotates the row of its disk, a part of the
old nodes, up to its length), and the name bound at most ten times plus a square of `n`, the physical nodes and the
decoders. -/
structure MoveGrowth (c n : ℕ) (s u : DirectState MacroState G k) : Prop where
  leaves : T.decoderNodeCount u.1.1 ≤ T.decoderNodeCount s.1.1 + 2
  phys : T.physNodeCount u.1.1 ≤ T.physNodeCount s.1.1 + c * (n + T.decoderNodeCount s.1.1 + 1)
  macroSize : u.1.1.macroSize ≤
    s.1.1.macroSize + c * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1) ^ 2
  size : stateMeasure u ≤ stateMeasure s +
    c * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1) ^ 3
  names : u.1.nameBound + 1 ≤ 10 * (s.1.nameBound + 1) +
    c * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1) ^ 2

/-- The bound on the decoder nodes over the `H` half steps of a run from `s₀`. -/
def ReplayTable.leafMax (s₀ : DirectState MacroState G k) (H : ℕ) : ℕ := T.decoderNodeCount s₀.1.1 + 2 * H

/-- The bound on the physical nodes over the `H` half steps of a run from `s₀`. -/
def ReplayTable.physMax (c n : ℕ) (s₀ : DirectState MacroState G k) (H : ℕ) : ℕ :=
  T.physNodeCount s₀.1.1 + c * H * (n + T.decoderNodeCount s₀.1.1 + 2 * H + 1)

/-- The bound on the macro size over the `H` half steps of a run from `s₀`. -/
def ReplayTable.macroMax (c n : ℕ) (s₀ : DirectState MacroState G k) (H : ℕ) : ℕ :=
  s₀.1.1.macroSize + c * H * (n + T.physMax c n s₀ H + T.leafMax s₀ H + 1) ^ 2

/-- The quantity raised to a power in the counts. -/
def ReplayTable.countBase (c n H : ℕ) (s₀ : DirectState MacroState G k) : ℕ :=
  n + T.physMax c n s₀ H + T.leafMax s₀ H + T.macroMax c n s₀ H + 1

/-- **The counts of the replay at the half step `h` of a run of `H` half steps from `s₀`** (Lemma 14.23). -/
structure ReplayBounds (c n H : ℕ) (s₀ : DirectState MacroState G k) (h : ℕ) (s : DirectState MacroState G k) :
    Prop where
  leaves : T.decoderNodeCount s.1.1 ≤ T.decoderNodeCount s₀.1.1 + 2 * h
  phys : T.physNodeCount s.1.1 ≤ T.physNodeCount s₀.1.1 + c * h * (n + T.decoderNodeCount s₀.1.1 + 2 * h + 1)
  macroSize : s.1.1.macroSize ≤ s₀.1.1.macroSize + c * h * (n + T.physMax c n s₀ H + T.leafMax s₀ H + 1) ^ 2
  size : stateMeasure s ≤ stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3
  names : s.1.nameBound + 1 ≤ (s₀.1.nameBound + 1 + c * T.countBase c n H s₀ ^ 2) * 11 ^ h

variable {T}

/-- The counts hold at the start of a run. -/
theorem ReplayBounds.start (c n H : ℕ) (s₀ : DirectState MacroState G k) : ReplayBounds T c n H s₀ 0 s₀ where
  leaves := by simp
  phys := by simp
  macroSize := by simp
  size := by simp
  names := by
    simp only [pow_zero, mul_one]
    omega

/-- **One step of bounded growth keeps the counts** (Lemma 14.23). -/
theorem ReplayBounds.step {c n H : ℕ} {s₀ : DirectState MacroState G k} {h : ℕ} {s u : DirectState MacroState G k}
    (b : ReplayBounds T c n H s₀ h s) (g : MoveGrowth T c n s u) (hh : h < H) :
    ReplayBounds T c n H s₀ (h + 1) u := by
  have hD : T.decoderNodeCount s.1.1 ≤ T.leafMax s₀ H := by
    unfold ReplayTable.leafMax; have := b.leaves; omega
  have hP : T.physNodeCount s.1.1 ≤ T.physMax c n s₀ H := by
    unfold ReplayTable.physMax
    refine b.phys.trans (Nat.add_le_add_left ?_ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hh.le) (by omega)
  have hA : s.1.1.macroSize ≤ T.macroMax c n s₀ H := by
    unfold ReplayTable.macroMax
    exact b.macroSize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh.le)) _)
  have hQ : n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1 ≤ T.countBase c n H s₀ := by
    unfold ReplayTable.countBase; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := g.leaves; have := b.leaves; omega
  · have e1 := g.phys
    have e2 := b.phys
    have e3 : c * (n + T.decoderNodeCount s.1.1 + 1) ≤ c * (n + T.decoderNodeCount s₀.1.1 + 2 * (h + 1) + 1) :=
      Nat.mul_le_mul_left _ (by have := b.leaves; omega)
    have e4 : c * h * (n + T.decoderNodeCount s₀.1.1 + 2 * h + 1) ≤
        c * h * (n + T.decoderNodeCount s₀.1.1 + 2 * (h + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
    calc T.physNodeCount u.1.1 ≤ T.physNodeCount s₀.1.1 + c * h * (n + T.decoderNodeCount s₀.1.1 + 2 * (h + 1) + 1) +
          c * (n + T.decoderNodeCount s₀.1.1 + 2 * (h + 1) + 1) := by omega
      _ = T.physNodeCount s₀.1.1 + c * (h + 1) * (n + T.decoderNodeCount s₀.1.1 + 2 * (h + 1) + 1) := by ring
  · have e1 := g.macroSize
    have e2 := b.macroSize
    have e3 : c * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1) ^ 2 ≤
        c * (n + T.physMax c n s₀ H + T.leafMax s₀ H + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    calc u.1.1.macroSize ≤ s₀.1.1.macroSize + c * h * (n + T.physMax c n s₀ H + T.leafMax s₀ H + 1) ^ 2 +
          c * (n + T.physMax c n s₀ H + T.leafMax s₀ H + 1) ^ 2 := by omega
      _ = s₀.1.1.macroSize + c * (h + 1) * (n + T.physMax c n s₀ H + T.leafMax s₀ H + 1) ^ 2 := by ring
  · have e1 := g.size
    have e2 := b.size
    have e3 : c * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1) ^ 3 ≤
        c * T.countBase c n H s₀ ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ 3)
    calc stateMeasure u ≤ stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3 + c * T.countBase c n H s₀ ^ 3 := by
          omega
      _ = stateMeasure s₀ + c * (h + 1) * T.countBase c n H s₀ ^ 3 := by ring
  · have e1 := g.names
    have e2 := b.names
    set X := s₀.1.nameBound + 1 + c * T.countBase c n H s₀ ^ 2 with hX
    have e3 : c * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1) ^ 2 ≤ c * T.countBase c n H s₀ ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have e4 : c * T.countBase c n H s₀ ^ 2 ≤ X * 11 ^ h := by
      have : 1 ≤ 11 ^ h := Nat.one_le_pow _ _ (by norm_num)
      calc c * T.countBase c n H s₀ ^ 2 ≤ X := by rw [hX]; omega
        _ = X * 1 := (mul_one X).symm
        _ ≤ X * 11 ^ h := Nat.mul_le_mul_left _ this
    calc u.1.nameBound + 1 ≤ 10 * (X * 11 ^ h) + X * 11 ^ h := by
          have := Nat.mul_le_mul_left 10 e2
          omega
      _ = X * 11 ^ (h + 1) := by ring

variable (T) in
/-- **The bound on the numbers of the states of a run** of `H` half steps from `s₀`, at the half
step `h` (Lemma 14.23): the
bound on the names of `ReplayBounds.names`, two to the bound on the measure of `ReplayBounds.size` (the words of the
program, their addresses and the positions in them, and the darts of the drawing, are below the measure or its power
of two), and the labels `Λ` of the table. It grows with `h` (`ReplayTable.numberMax_mono`), so a step of the run
bounds only the numbers it writes. -/
def ReplayTable.numberMax (Λ c n H : ℕ) (s₀ : DirectState MacroState G k) (h : ℕ) : ℕ :=
  (s₀.1.nameBound + 1 + c * T.countBase c n H s₀ ^ 2) * 11 ^ h +
    2 ^ (stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3) + Λ

/-- The bound on the numbers grows with the half step. -/
theorem ReplayTable.numberMax_mono {Λ c n H : ℕ} {s₀ : DirectState MacroState G k} {h h' : ℕ} (hh : h ≤ h') :
    T.numberMax Λ c n H s₀ h ≤ T.numberMax Λ c n H s₀ h' := by
  unfold ReplayTable.numberMax
  have e1 : 11 ^ h ≤ 11 ^ h' := Nat.pow_le_pow_right (by norm_num) hh
  have e2 : 2 ^ (stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3) ≤
      2 ^ (stateMeasure s₀ + c * h' * T.countBase c n H s₀ ^ 3) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)) _)
  have e3 := Nat.mul_le_mul_left (s₀.1.nameBound + 1 + c * T.countBase c n H s₀ ^ 2) e1
  omega

/-- **Two to the measure of a state of the run is at most the bound on its numbers** (Lemma 14.23): so are the words of
its program, their addresses and the positions in them, and the darts of its drawing. -/
theorem ReplayBounds.pow_measure_le_numberMax {Λ c n H : ℕ} {s₀ : DirectState MacroState G k} {h : ℕ}
    {s : DirectState MacroState G k} (b : ReplayBounds T c n H s₀ h s) :
    2 ^ stateMeasure s ≤ T.numberMax Λ c n H s₀ h := by
  have e : 2 ^ stateMeasure s ≤ 2 ^ (stateMeasure s₀ + c * h * T.countBase c n H s₀ ^ 3) :=
    Nat.pow_le_pow_right (by norm_num) b.size
  unfold ReplayTable.numberMax
  omega

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {Prog : Type} {progBits : BitEncoding Prog}

/-- The measure of an input for the counts of the replay: its size and the darts of its live map. -/
def inputMeasure (shoreBit : Input D → ℕ → Bool) (x : Input D) : ℕ :=
  (InputBits D).size x + (liveMapAt shoreBit x 0).count

variable (T) in
/-- **The invariant of the replay at its prefixes** (for Lemma 14.13): after `clock` moves of the replay of
the input `x`, the state is route-typed, its positions are anchored (`anchor`), its numbers are below the bound on the
numbers of the run at its half step (`ReplayTable.numberMax`, with the labels `Λ` of the table), its nesting record
has at most one entry per port, no ribbon carries the leg name of a white dart of the live map, and its counts are
bounded as in Lemma 14.23 at the half step `2·clock` of the `2·|trace|` half steps of the run from the seed, with the
measure of the input (`inputMeasure`). -/
structure ReplayGood (Rt : RouteTyping) (anchor : MacroState → Prop) (Λ c : ℕ) (shoreBit : Input D → ℕ → Bool)
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits) (x : Input D) (clock : ℕ)
    (s : DirectState MacroState G k) : Prop where
  typed : s.1.RouteTyped T Rt
  anchored : anchor s.1
  numbers : s.1.NumbersBelow
    (T.numberMax Λ c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x) (2 * clock))
  /-- The nesting record has at most one entry per port (Lemma 14.23: one entry per component,
  `Macro.length_nestingOf_le`
  for the record written by a move). -/
  nested : s.1.nesting.length ≤ (portList s.1.1.2.2).length
  /-- The leg name of a white dart of the live map names no ribbon. -/
  whiteLegs : ∀ i < (liveMapAt shoreBit x clock).count, (liveMapAt shoreBit x clock).black i = false →
    legName ((liveMapAt shoreBit x clock).name i) ∉ s.1.1.ribbonNames
  bounds : ReplayBounds T c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x) (2 * clock) s

variable (T) in
/-- The invariant after the core of a move, before its retirement: the half step `2·clock + 1`. -/
structure ReplayGoodDetached (Rt : RouteTyping) (anchor : MacroState → Prop) (Λ c : ℕ) (shoreBit : Input D → ℕ → Bool)
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits) (x : Input D) (clock : ℕ)
    (s : DirectState MacroState G k) : Prop where
  typed : s.1.RouteTyped T Rt
  anchored : anchor s.1
  numbers : s.1.NumbersBelow
    (T.numberMax Λ c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1))
  /-- The nesting record has at most one entry per port. -/
  nested : s.1.nesting.length ≤ (portList s.1.1.2.2).length
  /-- The leg name of a white dart of the live map after the cut names no ribbon. -/
  whiteLegs : ∀ i < (liveMapAt shoreBit x (clock + 1)).count, (liveMapAt shoreBit x (clock + 1)).black i = false →
    legName ((liveMapAt shoreBit x (clock + 1)).name i) ∉ s.1.1.ribbonNames
  bounds : ReplayBounds T c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) s

end SymPlGH.Record.Direct
