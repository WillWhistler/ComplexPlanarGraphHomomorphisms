module

public import SymPlGH.Evaluation.Odd.Typed.Actual
public import SymPlGH.Problem.Marked.MarkedSourceTurn
public import SymPlGH.Problem.Placed.PlacedUnaryField
public import SymPlGH.Problem.Placed.PlacedUnaryPalette
public import SymPlGH.Problem.NativeSeam.NativeSeamParallelRefinement
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.Marked.MarkedRectangularParallel
public import SymPlGH.Problem.Marked.MarkedCopyGatheringValue
public import SymPlGH.Problem.Marked.MarkedCopyKeptCurrents
public import SymPlGH.Problem.Marked.MarkedOpenSiteArc

/-!
# The charge letters of the palette and the coupons of the vertex expansion

Lemma 15.6 (the cyclic palette: the charge objects `V_(s,u)`, the coordinate products and their
adjoints, the source `U: V_(R,-1) → V_(L,1)`, every field of residue `r` a coupon on `V_(s,-r)`),
Lemma 15.7 (the vertex expansion: coordinate products adding the charges, the field at the root, one
`U` on every edge) and Section 15 (the legs `V_s`, `V_s^v` of charges `-1`, `1`).

The letters of the expanded diagram are the typed letters `(s, c)` of the palette, read on the colours
of the shore `s` with the identity chart. A matrix between typed words is a palette map
(`IsPaletteMap`) if it is a nonzero multiple of the reading of a typed diagram; palette maps are
closed under composition, tensor product, adjoint and nonzero scalars. The coupons are palette maps:

* `isPaletteMap_of_op`: the matrix of a marked operator;
* `retargetCurrents`: only the current of the shore of a letter is tested, so an operator carries
  over to letters whose currents agree on their own shores;
* `letterChart`, `letterChart_isometry`, `letterChart_range_diagram`: the chart of a letter of
  dimension `q`, an isometry whose range projection is the identity diagram;
* `isPaletteMap_state`, `isPaletteMap_rightField`, `isPaletteMap_leftField`: the table of an actual
  one-port gadget is a state on the letter of its port current, so a placed field of grade `g` is a
  state on a letter of current `-g`;
* `isPaletteMap_unit`, `isPaletteMap_counit`: all ones, on a letter of current zero;
* `isPaletteMap_cup`, `isPaletteMap_cap`: the bent strand on the letters `(s, u)`, `(s, -u)`;
* `isPaletteMap_product`, `isPaletteMap_coproduct`: the coordinate product `(s, a) (s, b) → (s, a + b)`
  (two strands with their output vertices identified) and its adjoint, with no sign;
* `isPaletteMap_sourceTurn`, `isPaletteMap_sourceTurnTranspose`: one edge, from a letter of current
  `-1` to a letter of current `1` on the other shore;
* `isPaletteMap_edgeCap`: one edge closed by a cap, on the left and right legs of current `-1`;
* `isPaletteMap_stateLeft`: the leg expansion `v ↦ σ ⊗ v` by a palette state `σ`;
* `IsPaletteMap.compress`: a palette map read through charts is a multiple of a compression of a
  typed diagram, the form of `TypedRealization.Realizes`.

Every construction is plane: strands are theta wires, the product gathers two adjacent output
vertices of two strands placed side by side, cups bend a strand, an edge is one original edge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped BigOperators Kronecker Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (emb : P.field.K →+* ℂ)

/-- **A palette map** between typed words: a nonzero multiple of the reading of a typed diagram. -/
def IsPaletteMap {X Y : Word (Letter R)} (M : Mat (fun _ : Letter R => q) X Y) : Prop :=
  ∃ (F : Diagram (typedAlphabet R emb).Gen X Y) (κ : ℂ), κ ≠ 0 ∧ (typedAlphabet R emb).read' F = κ • M

variable {emb}

/-- A matrix whose reading table is a nonzero multiple of the table of a marked operator is a
    palette map. -/
theorem isPaletteMap_of_op {X Y : Word (Letter R)} (G : Op X Y) {M : Mat (fun _ : Letter R => q) X Y}
    {κ : ℂ} (live : κ ≠ 0) (read : readTable emb G = κ • M) : IsPaletteMap emb M :=
  ⟨.gen G, κ, live, read⟩

/-- Identities are palette maps. -/
theorem isPaletteMap_one (X : Word (Letter R)) : IsPaletteMap emb (1 : Mat (fun _ : Letter R => q) X X) :=
  ⟨.id X, 1, one_ne_zero, (one_smul _ _).symm⟩

/-- Nonzero multiples of palette maps are palette maps. -/
theorem IsPaletteMap.smul {X Y : Word (Letter R)} {M : Mat (fun _ : Letter R => q) X Y}
    (h : IsPaletteMap emb M) {c : ℂ} (hc : c ≠ 0) : IsPaletteMap emb (c • M) := by
  obtain ⟨F, κ, live, read⟩ := h
  refine ⟨F, κ / c, div_ne_zero live hc, ?_⟩
  rw [read, smul_smul, div_mul_cancel₀ _ hc]

/-- A matrix with a nonzero palette multiple is a palette map. -/
theorem IsPaletteMap.of_smul {X Y : Word (Letter R)} {M : Mat (fun _ : Letter R => q) X Y}
    {c : ℂ} (h : IsPaletteMap emb (c • M)) (hc : c ≠ 0) : IsPaletteMap emb M := by
  obtain ⟨F, κ, live, read⟩ := h
  exact ⟨F, κ * c, mul_ne_zero live hc, by rw [read, smul_smul]⟩

/-- Palette maps compose. -/
theorem IsPaletteMap.comp {X Y Z : Word (Letter R)} {M : Mat (fun _ : Letter R => q) X Y}
    {N : Mat (fun _ : Letter R => q) Y Z} (hM : IsPaletteMap emb M) (hN : IsPaletteMap emb N) :
    IsPaletteMap emb (N * M) := by
  obtain ⟨F, κ, live, read⟩ := hM
  obtain ⟨G, ν, live', readN⟩ := hN
  refine ⟨.comp F G, ν * κ, mul_ne_zero live' live, ?_⟩
  change (typedAlphabet R emb).read' G * (typedAlphabet R emb).read' F = _
  rw [read, readN, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Kronecker products of palette maps are palette maps. -/
theorem IsPaletteMap.tensor {X Y Z W : Word (Letter R)} {M : Mat (fun _ : Letter R => q) X Y}
    {N : Mat (fun _ : Letter R => q) Z W} (hM : IsPaletteMap emb M) (hN : IsPaletteMap emb N) :
    IsPaletteMap emb (show Mat (fun _ : Letter R => q) (.tensor X Z) (.tensor Y W) from M ⊗ₖ N) := by
  obtain ⟨F, κ, live, read⟩ := hM
  obtain ⟨G, ν, live', readN⟩ := hN
  refine ⟨.tensor F G, κ * ν, mul_ne_zero live live', ?_⟩
  change (typedAlphabet R emb).read' F ⊗ₖ (typedAlphabet R emb).read' G = _
  rw [read, readN, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

/-- Adjoints of palette maps are palette maps. -/
theorem IsPaletteMap.adjoint {X Y : Word (Letter R)} {M : Mat (fun _ : Letter R => q) X Y}
    (hM : IsPaletteMap emb M) : IsPaletteMap emb Mᴴ := by
  obtain ⟨F, κ, live, read⟩ := hM
  refine ⟨.adjoint F, star κ, star_ne_zero.mpr live, ?_⟩
  change ((typedAlphabet R emb).read' F)ᴴ = _
  rw [read, Matrix.conjTranspose_smul]

/-- The neutrality of a current on a shore is additive. -/
theorem currentNeutral_add {s : Bool} {x y : R.PortCurrent} (hx : R.CurrentNeutral s x)
    (hy : R.CurrentNeutral s y) : R.CurrentNeutral s (x + y) := by
  cases s
  · change (x + y).1 = 0
    rw [Prod.fst_add, show x.1 = 0 from hx, show y.1 = 0 from hy, add_zero]
  · change (x + y).2 = 0
    rw [Prod.snd_add, show x.2 = 0 from hx, show y.2 = 0 from hy, add_zero]

/-- A marked operator at currents agreeing with `p`, `q` on the shores of its letters. -/
def retargetCurrents {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent}
    {p' : Fin a → R.PortCurrent} {o o' : Fin b → R.PortCurrent} (G : MarkedRectangularOperator R u v p o)
    (hp : ∀ i, R.CurrentNeutral (u i) (p' i - p i)) (ho : ∀ i, R.CurrentNeutral (v i) (o i - o' i)) :
    MarkedRectangularOperator R u v p' o' where
  gadget := G.gadget
  entry i := by
    have h := currentNeutral_add (G.entry i) (hp i)
    rwa [add_add_sub_cancel] at h
  exit i := by
    have h := currentNeutral_add (G.exit i) (ho i)
    rwa [sub_add_sub_cancel] at h

/-- Retargeting the currents of an operator keeps its table. -/
theorem table_retargetCurrents {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent}
    {p' : Fin a → R.PortCurrent} {o o' : Fin b → R.PortCurrent} (G : MarkedRectangularOperator R u v p o)
    (hp : ∀ i, R.CurrentNeutral (u i) (p' i - p i)) (ho : ∀ i, R.CurrentNeutral (v i) (o i - o' i)) :
    (retargetCurrents G hp ho).table = G.table := rfl


/-! ### One edge -/

/-- **The source** `U : V_(R,-1) → V_(L,1)` (Lemma 15.6): one edge from the right letter of current `-1`
to the left letter of current `1`, reading `B(y, x)` from the right colour `x` to the left colour `y`. -/
theorem isPaletteMap_sourceTurn {u o : R.PortCurrent} (hu : u.2 = -1) (ho : o.1 = 1) :
    IsPaletteMap emb (X := .letter (true, u)) (Y := .letter (false, o))
      (Matrix.of fun y x => emb (P.block y x)) := by
  have hp : ∀ i : Fin 1, R.CurrentNeutral ((fun _ : Fin 1 => true) i) ((fun _ => u) i - (fun _ => -1) i) := by
    intro _
    change (u - -1).2 = 0
    rw [Prod.snd_sub, hu]
    change (-1 : ZMod R.rightOrder) - -1 = 0
    rw [sub_self]
  have ho' : ∀ i : Fin 1, R.CurrentNeutral ((fun _ : Fin 1 => false) i) ((fun _ => 1) i - (fun _ => o) i) := by
    intro _
    change ((1 : R.PortCurrent) - o).1 = 0
    rw [Prod.fst_sub, ho]
    change (1 : ZMod R.leftOrder) - 1 = 0
    rw [sub_self]
  let G : MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false) (fun _ => u)
    (fun _ => o) := retargetCurrents (markedSourceTurn R) hp ho'
  refine isPaletteMap_of_op (X := .letter (true, u)) (Y := .letter (false, o)) G one_ne_zero ?_
  funext y x
  change emb ((markedSourceTurn R).table (fun _ => Sum.inl y) (fun _ => Sum.inr x)) = _
  rw [markedSourceTurn_table, one_smul]
  rfl

/-- **The transposed source**: one edge from the left letter of current `-1` to the right letter of
current `1`, reading `B(x, y)` from the left colour `x` to the right colour `y`. -/
theorem isPaletteMap_sourceTurnTranspose {u o : R.PortCurrent} (hu : u.1 = -1) (ho : o.2 = 1) :
    IsPaletteMap emb (X := .letter (false, u)) (Y := .letter (true, o))
      (Matrix.of fun y x => emb (P.block x y)) := by
  have hp : ∀ i : Fin 1, R.CurrentNeutral ((fun _ : Fin 1 => false) i) ((fun _ => u) i - (fun _ => -1) i) := by
    intro _
    change (u - -1).1 = 0
    rw [Prod.fst_sub, hu]
    change (-1 : ZMod R.leftOrder) - -1 = 0
    rw [sub_self]
  have ho' : ∀ i : Fin 1, R.CurrentNeutral ((fun _ : Fin 1 => true) i) ((fun _ => 1) i - (fun _ => o) i) := by
    intro _
    change ((1 : R.PortCurrent) - o).2 = 0
    rw [Prod.snd_sub, ho]
    change (1 : ZMod R.rightOrder) - 1 = 0
    rw [sub_self]
  let G : MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) (fun _ => u)
    (fun _ => o) := retargetCurrents (markedSourceTurnTranspose R) hp ho'
  refine isPaletteMap_of_op (X := .letter (false, u)) (Y := .letter (true, o)) G one_ne_zero ?_
  funext y x
  change emb ((markedSourceTurnTranspose R).table (fun _ => Sum.inr y) (fun _ => Sum.inl x)) = _
  have h := congrFun (congrFun (markedSourceTurn_table_transpose R) (fun _ => Sum.inl x))
    (fun _ => Sum.inr y)
  rw [Matrix.transpose_apply, markedSourceTurn_table] at h
  rw [← h, one_smul]
  rfl

/-! ### States -/


/-- The output-only view of a one-port gadget at a current agreeing with its port current. -/
def stateCore {s : Bool} (G : ResidueBoundaryGadget R (fun _ : Fin 1 => s)) (c : R.PortCurrent)
    (hc : R.CurrentNeutral s (G.portCurrent 0 - c)) :
    MarkedRectangularOperator R Fin.elim0 (fun _ : Fin 1 => s) Fin.elim0 (fun _ => c) :=
  retargetCurrents G.allOutput (fun i => i.elim0) (fun i => by fin_cases i; exact hc)

/-- The state of a one-port gadget on a letter whose current is the port current on its shore. -/
def stateOp {s : Bool} (G : ResidueBoundaryGadget R (fun _ : Fin 1 => s)) (c : R.PortCurrent)
    (hc : R.CurrentNeutral s (G.portCurrent 0 - c)) : Op (.empty : Word (Letter R)) (.letter (s, c)) :=
  (stateCore G c hc).castWordsAndCurrents (u' := shores (.empty : Word (Letter R)))
    (v' := shores (.letter (s, c))) (p' := currents (.empty : Word (Letter R)))
    (q' := currents (.letter (s, c))) (funext fun i => i.elim0) rfl (funext fun i => i.elim0) rfl

/-- The table of the state core is the gadget tensor. -/
theorem table_stateCore {s : Bool} (G : ResidueBoundaryGadget R (fun _ : Fin 1 => s)) (c : R.PortCurrent)
    (hc : R.CurrentNeutral s (G.portCurrent 0 - c)) (y : Fin 1 → Fin q ⊕ Fin q) (x : Fin 0 → Fin q ⊕ Fin q) :
    (stateCore G c hc).table y x = G.tensor y := by
  unfold stateCore
  rw [table_retargetCurrents]
  unfold MarkedRectangularOperator.table ResidueBoundaryGadget.allOutput
  rw [Matrix.of_apply, ResidueBoundaryGadget.castMarkedWord_tensor,
    ResidueBoundaryGadget.castMarkedBoundary_tensor]
  refine congrArg G.tensor (funext fun i => ?_)
  have e : i = 0 := Subsingleton.elim _ _
  subst e
  rfl

/-- The read table of the state operator at `(y, x)` is the embedded gadget tensor at the shore
    colours of `y`. -/
theorem readTable_stateOp {s : Bool} (G : ResidueBoundaryGadget R (fun _ : Fin 1 => s)) (c : R.PortCurrent)
    (hc : R.CurrentNeutral s (G.portCurrent 0 - c)) (y : Fin q) (x : Unit) :
    readTable emb (stateOp G c hc) y x = emb (G.tensor (fun _ => shoreColour s y)) := by
  have key : (stateOp G c hc).table = (stateCore G c hc).table :=
    MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _
  have h := congrFun (congrFun key (colours (.letter (s, c)) y)) (colours (.empty : Word (Letter R)) x)
  exact (congrArg emb h).trans (congrArg emb (table_stateCore G c hc _ _))

/-- **The table of an actual one-port gadget is a state** on the letter of its port current. -/
theorem isPaletteMap_state {s : Bool} (G : ResidueBoundaryGadget R (fun _ : Fin 1 => s)) (c : R.PortCurrent)
    (hc : R.CurrentNeutral s (G.portCurrent 0 - c)) :
    IsPaletteMap emb (X := .empty) (Y := .letter (s, c))
      (Matrix.of fun y _ => emb (G.tensor (fun _ => shoreColour s y))) :=
  isPaletteMap_of_op (stateOp G c hc) one_ne_zero (by
    funext y x
    rw [readTable_stateOp, one_smul]
    rfl)

/-- A placed field is a palette state with the scale of its placement removed. -/
theorem isPaletteMap_placed {s : Bool} {g : ZMod (R.shoreOrder s)} {table : UnmarkedUnary.Colour q q s → P.field.K}
    (A : PlacedUnaryField R s g table) (c : R.PortCurrent) (hc : R.CurrentNeutral s (A.gadget.portCurrent 0 - c)) :
    IsPaletteMap emb (X := .empty) (Y := .letter (s, c))
      (Matrix.of fun y _ => emb (table ⟨shoreColour s y, shoreSide_shoreColour s y⟩)) := by
  have hs := isPaletteMap_state (emb := emb) A.gadget c hc
  have eq : (Matrix.of fun y (_ : Unit) => emb (A.gadget.tensor (fun _ => shoreColour s y)) :
      Matrix (Fin q) Unit ℂ) =
      emb A.scale • Matrix.of fun y (_ : Unit) => emb (table ⟨shoreColour s y, shoreSide_shoreColour s y⟩) := by
    funext y x
    have r := A.read ⟨shoreColour s y, shoreSide_shoreColour s y⟩
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (fun _ : Fin 1 => shoreColour s y) = fun _ => (⟨shoreColour s y, shoreSide_shoreColour s y⟩ :
      UnmarkedUnary.Colour q q s).val from rfl, r, map_mul]
  rw [eq] at hs
  exact hs.of_smul ((map_ne_zero emb).mpr A.scaleLive)

/-- **A placed right field of grade `g`** is a state on the right letter of current `-g`. -/
theorem isPaletteMap_rightField {g : ZMod (R.shoreOrder true)} {f : Fin q → P.field.K}
    (A : PlacedUnaryField R true g (f ∘ rightUnaryIndex)) {c : R.PortCurrent} (hc : c.2 = -g) :
    IsPaletteMap emb (X := .empty) (Y := .letter (true, c)) (Matrix.of fun y _ => emb (f y)) := by
  have neutral : R.CurrentNeutral true (A.gadget.portCurrent 0 - c) := by
    change (A.gadget.portCurrent 0 - c).2 = 0
    have h := A.compensated
    rw [ResidueBoundaryGadget.unaryCurrent_right] at h
    rw [Prod.snd_sub, hc]
    generalize ((A.gadget.portCurrent 0).2 : ZMod (R.shoreOrder true)) = x at h ⊢
    subst h
    exact sub_eq_zero.mpr (neg_neg x).symm
  exact isPaletteMap_placed A c neutral

/-- **A placed left field of grade `g`** is a state on the left letter of current `-g`. -/
theorem isPaletteMap_leftField {g : ZMod (R.shoreOrder false)} {f : Fin q → P.field.K}
    (A : PlacedUnaryField R false g (f ∘ leftUnaryIndex)) {c : R.PortCurrent} (hc : c.1 = -g) :
    IsPaletteMap emb (X := .empty) (Y := .letter (false, c)) (Matrix.of fun y _ => emb (f y)) := by
  have neutral : R.CurrentNeutral false (A.gadget.portCurrent 0 - c) := by
    change (A.gadget.portCurrent 0 - c).1 = 0
    have h := A.compensated
    rw [ResidueBoundaryGadget.unaryCurrent_left] at h
    rw [Prod.fst_sub, hc]
    generalize ((A.gadget.portCurrent 0).1 : ZMod (R.shoreOrder false)) = x at h ⊢
    subst h
    exact sub_eq_zero.mpr (neg_neg x).symm
  exact isPaletteMap_placed A c neutral

/-- **The unit state** (all ones) on a letter of current zero on its shore. -/
theorem isPaletteMap_unit (s : Bool) {c : R.PortCurrent} (hc : R.CurrentNeutral s c) :
    IsPaletteMap emb (X := .empty) (Y := .letter (s, c)) (Matrix.of fun _ _ => (1 : ℂ)) := by
  let A := PlacedUnaryField.ofWord R s []
  have neutral : R.CurrentNeutral s (A.gadget.portCurrent 0 - c) := by
    have h := A.compensated
    cases s
    · rw [ResidueBoundaryGadget.unaryCurrent_left] at h
      simp only [EffectiveProduct.markGrade, List.map_nil, List.sum_nil, Nat.cast_zero] at h
      change (A.gadget.portCurrent 0 - c).1 = 0
      have hc' : c.1 = 0 := hc
      rw [Prod.fst_sub, hc', sub_zero]
      exact neg_eq_zero.mp h
    · rw [ResidueBoundaryGadget.unaryCurrent_right] at h
      simp only [EffectiveProduct.markGrade, List.map_nil, List.sum_nil, Nat.cast_zero] at h
      change (A.gadget.portCurrent 0 - c).2 = 0
      have hc' : c.2 = 0 := hc
      rw [Prod.snd_sub, hc', sub_zero]
      exact neg_eq_zero.mp h
  have hp := isPaletteMap_placed (emb := emb) A c neutral
  convert hp using 2
  funext y x
  simp [shoreWordValue]


/-! ### Strands, cups and coordinate products -/

/-- The shore colouring is injective. -/
theorem shoreColour_injective (s : Bool) : Function.Injective (shoreColour (q := q) s) := by
  intro x y h
  cases s
  · exact Sum.inl_injective h
  · exact Sum.inr_injective h

/-- The reading of a theta wire on colours of its shore. -/
theorem letterWire_read {s : Bool} {u : R.PortCurrent} {m : ℕ}
    (G : MarkedRectangularOperator R (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) (fun _ => u) (fun _ => u))
    (read : ∀ (y x : Fin 1 → Fin q ⊕ Fin q), emb (G.table y x) =
      if (∀ j, shoreSide (y j) = s) ∧ y = x then (q : ℂ) ^ m else 0)
    (y x : Fin q) :
    emb (G.table (fun _ => shoreColour s y) (fun _ => shoreColour s x)) = if y = x then (q : ℂ) ^ m else 0 := by
  rw [read]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (shoreColour_injective s (congrFun h1.2 0)) h2
  · exact absurd ⟨fun _ => shoreSide_shoreColour s y, by rw [h2]⟩ h1
  · rfl

variable (emb) in
/-- The theta wire of a letter, from theta data. -/
theorem exists_letterWire (T : ThetaData R emb) (s : Bool) (u : R.PortCurrent) :
    ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) (fun _ => u) (fun _ => u))
      (m : ℕ), ∀ y x : Fin q,
        emb (G.table (fun _ => shoreColour s y) (fun _ => shoreColour s x)) = if y = x then (q : ℂ) ^ m else 0 := by
  obtain ⟨G, m, _, read⟩ := exists_thetaWire R emb T.period T.positive T.leftDiv T.rightDiv T.hadamard
    T.torsion s u
  exact ⟨G, m, letterWire_read G read⟩

/-- **The cup** `Σ_y e_y ⊗ e_y` on the letters `(s, u)` and `(s, -u)` (a bent strand). -/
theorem isPaletteMap_cup (T : ThetaData R emb) (s : Bool) (u : R.PortCurrent) :
    IsPaletteMap emb (X := .empty) (Y := .tensor (.letter (s, u)) (.letter (s, -u)))
      (Matrix.of fun yy _ => if yy.1 = yy.2 then (1 : ℂ) else 0) := by
  obtain ⟨G, m, read⟩ := exists_letterWire emb T s u
  let C : Op (.empty : Word (Letter R)) (.tensor (.letter (s, u)) (.letter (s, -u))) :=
    G.bendInput.castWordsAndCurrents (funext fun i => i.elim0)
      (shores_tensor (.letter (s, u)) (.letter (s, -u))).symm
      (funext fun i => i.elim0) (currents_tensor (.letter (s, u)) (.letter (s, -u))).symm
  have key : C.table = G.bendInput.table := MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _
  have live : ((q : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr T.colours.ne')
  refine isPaletteMap_of_op C live ?_
  funext yy x
  obtain ⟨y₁, y₂⟩ := yy
  have h := congrFun (congrFun key (colours (.tensor (.letter (s, u)) (.letter (s, -u))) (y₁, y₂)))
    (colours (.empty : Word (Letter R)) x)
  change emb (C.table _ _) = _
  rw [h, colours_tensor, show colours (.empty : Word (Letter R)) x = Fin.elim0 from funext fun i => i.elim0]
  change emb (G.bendInput.table (Fin.append (fun _ => shoreColour s y₁)
    ((fun _ => shoreColour s y₂) ∘ Fin.rev)) Fin.elim0) = _
  rw [MarkedRectangularOperator.table_bendInput, read]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem product_tail (s : Bool) : ∀ j : Fin (1 + 1),
    operatorContour (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s))
      (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) (Fin.natAdd 2 j) = s := by
  intro j; fin_cases j <;> rfl

theorem product_word (s : Bool) :
    ResidueBoundaryGadget.copyGatherWord (a := 2) (b := 1)
      (operatorContour (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s))
        (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s))) s =
      operatorContour (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) (fun _ : Fin 1 => s) := by
  funext i; fin_cases i <;> rfl

/-- The two strands placed side by side with their output vertices identified: the coordinate
product of two letters of one shore, at the sum of their currents. -/
def productCore {s : Bool} {a b : R.PortCurrent}
    (A : MarkedRectangularOperator R (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) (fun _ => a) (fun _ => a))
    (B : MarkedRectangularOperator R (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) (fun _ => b) (fun _ => b)) :
    MarkedRectangularOperator R (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) (fun _ : Fin 1 => s)
      (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) (fun _ => a + b) where
  gadget := product_word s ▸ ((A.parallel B).gadget.gatherMarkedCopy (a := 2) (b := 1) s (product_tail s))
  entry i := by
    rw [ResidueBoundaryGadget.castMarkedWord_current]
    rw [ResidueBoundaryGadget.gatherMarkedCopy_keptCurrent]
    exact (A.parallel B).entry i
  exit j := by
    rw [ResidueBoundaryGadget.castMarkedWord_current]
    have e : (Fin.natAdd 2 j : Fin (2 + 1)) = Fin.last 2 := by fin_cases j; rfl
    rw [e]
    have hsum := (A.parallel B).gadget.gatherMarkedCopy_current_sum (a := 2) (b := 1) s (product_tail s)
    have h0 : R.CurrentNeutral s ((A.parallel B).gadget.portCurrent (Fin.natAdd 2 0) - a) :=
      (A.parallel B).exit 0
    have h1 : R.CurrentNeutral s ((A.parallel B).gadget.portCurrent (Fin.natAdd 2 1) - b) :=
      (A.parallel B).exit 1
    have split :
        ((A.parallel B).gadget.gatherMarkedCopy (a := 2) (b := 1) s (product_tail s)).portCurrent (Fin.last 2) -
            (a + b) =
          (((A.parallel B).gadget.gatherMarkedCopy (a := 2) (b := 1) s (product_tail s)).portCurrent (Fin.last 2) -
            ∑ k : Fin (1 + 1), (A.parallel B).gadget.portCurrent (Fin.natAdd 2 k)) +
          (((A.parallel B).gadget.portCurrent (Fin.natAdd 2 0) - a) +
            ((A.parallel B).gadget.portCurrent (Fin.natAdd 2 1) - b)) := by
      rw [Fin.sum_univ_two]
      abel
    change R.CurrentNeutral s (_ - (a + b))
    rw [split]
    exact currentNeutral_add hsum (currentNeutral_add h0 h1)

/-- The table of the product core at `(z, x ++ y)` is the product of the tables of `A` at `(z, x)`
    and of `B` at `(z, y)`. -/
theorem table_productCore {s : Bool} {a b : R.PortCurrent}
    (A : MarkedRectangularOperator R (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) (fun _ => a) (fun _ => a))
    (B : MarkedRectangularOperator R (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) (fun _ => b) (fun _ => b))
    (x y z : Fin 1 → Fin q ⊕ Fin q) :
    (productCore A B).table z (Fin.append x y) = A.table z x * B.table z y := by
  conv_lhs => unfold MarkedRectangularOperator.table productCore
  rw [Matrix.of_apply, ResidueBoundaryGadget.castMarkedWord_tensor, ResidueBoundaryGadget.gatherMarkedCopy_tensor]
  have pins : SymPlGH.copyGatherPins (a := 2) (b := 1) (operatorContour (Fin.append x y) z) =
      operatorContour (Fin.append x y) (Fin.append z z) := by
    funext i; fin_cases i <;> rfl
  rw [pins]
  exact MarkedRectangularOperator.table_parallel A B x y z z


/-- **The coordinate product** `e_x ⊗ e_y ↦ [x = y] e_x` of the letters `(s, a)` and `(s, b)` into
the letter `(s, a + b)` (Lemmas 15.6 and 15.7: the charges add). -/
theorem isPaletteMap_product (T : ThetaData R emb) (s : Bool) (a b : R.PortCurrent) :
    IsPaletteMap emb (X := .tensor (.letter (s, a)) (.letter (s, b))) (Y := .letter (s, a + b))
      (Matrix.of fun z xy => if xy.1 = z ∧ xy.2 = z then (1 : ℂ) else 0) := by
  obtain ⟨A, m, readA⟩ := exists_letterWire emb T s a
  obtain ⟨B, n, readB⟩ := exists_letterWire emb T s b
  let C : Op (.tensor (.letter (s, a)) (.letter (s, b))) (.letter (s, a + b)) :=
    (productCore A B).castWordsAndCurrents (shores_tensor (.letter (s, a)) (.letter (s, b))).symm rfl
      (currents_tensor (.letter (s, a)) (.letter (s, b))).symm rfl
  have key : C.table = (productCore A B).table :=
    MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _
  have live : ((q : ℂ) ^ m * (q : ℂ) ^ n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr T.colours.ne'))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr T.colours.ne'))
  refine isPaletteMap_of_op C live ?_
  funext z xy
  obtain ⟨x, y⟩ := xy
  have h := congrFun (congrFun key (colours (.letter (s, a + b)) z))
    (colours (.tensor (.letter (s, a)) (.letter (s, b))) (x, y))
  change emb (C.table _ _) = _
  rw [h, colours_tensor]
  change emb ((productCore A B).table (fun _ => shoreColour s z)
    (Fin.append (fun _ => shoreColour s x) (fun _ => shoreColour s y))) = _
  rw [table_productCore, map_mul, readA, readB]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hx : z = x
  · subst hx
    by_cases hy : z = y
    · subst hy
      simp
    · simp [hy, Ne.symm hy]
  · simp [hx, Ne.symm hx]

/-- **The coordinate coproduct** `e_z ↦ e_z ⊗ e_z` from the letter `(s, a + b)` into `(s, a)` and
`(s, b)`, the adjoint of the product. -/
theorem isPaletteMap_coproduct (T : ThetaData R emb) (s : Bool) (a b : R.PortCurrent) :
    IsPaletteMap emb (X := .letter (s, a + b)) (Y := .tensor (.letter (s, a)) (.letter (s, b)))
      (Matrix.of fun xy z => if xy.1 = z ∧ xy.2 = z then (1 : ℂ) else 0) := by
  convert (isPaletteMap_product T s a b).adjoint using 1
  funext xy z
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- **The counit** (all ones) on a letter of current zero on its shore. -/
theorem isPaletteMap_counit (s : Bool) {c : R.PortCurrent} (hc : R.CurrentNeutral s c) :
    IsPaletteMap emb (X := .letter (s, c)) (Y := .empty) (Matrix.of fun _ _ => (1 : ℂ)) := by
  convert (isPaletteMap_unit (emb := emb) s hc).adjoint using 1
  funext x y
  simp

/-- **The cap** `e_y ⊗ e_y' ↦ [y = y']` on the letters `(s, u)` and `(s, -u)`. -/
theorem isPaletteMap_cap (T : ThetaData R emb) (s : Bool) (u : R.PortCurrent) :
    IsPaletteMap emb (X := .tensor (.letter (s, u)) (.letter (s, -u))) (Y := .empty)
      (Matrix.of fun _ yy => if yy.1 = yy.2 then (1 : ℂ) else 0) := by
  convert (isPaletteMap_cup T s u).adjoint using 1
  funext x yy
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs <;> simp


/-! ### The coupons of the expanded diagram -/

/-- **The leg expansion** `v ↦ σ ⊗ v` by a state `σ` on a letter `d`, into the word `d c`
(Section 15, with `σ` the seed). -/
theorem isPaletteMap_stateLeft {d c : Letter R} {σ : Fin q → ℂ}
    (hσ : IsPaletteMap emb (X := .empty) (Y := .letter d) (Matrix.of fun y _ => σ y)) :
    IsPaletteMap emb (X := .letter c) (Y := .tensor (.letter d) (.letter c))
      (Matrix.of fun yz x => σ yz.1 * if yz.2 = x then 1 else 0) := by
  have U : IsPaletteMap emb (X := .letter c) (Y := .tensor .empty (.letter c))
      (ofEquiv (Equiv.uniqueProd (Fin q) Unit))ᴴ :=
    ⟨.adjoint (.unitL _), 1, one_ne_zero, by rw [one_smul]; rfl⟩
  have H := U.comp (hσ.tensor (isPaletteMap_one (emb := emb) (.letter c)))
  convert H using 1
  funext yz x
  obtain ⟨y, z⟩ := yz
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Matrix.conjTranspose_apply, ofEquiv_apply]
  simp [Equiv.uniqueProd]


/-! ### The charts of the letters -/

/-- **The chart of a letter of dimension `n = q`** placed on a typed palette letter: the identity of
the colours, read through `n = q`. -/
def letterChart {n : ℕ} (h : n = q) : Matrix (Fin q) (Fin n) ℂ :=
  Matrix.of fun i j => if i = Fin.cast h j then 1 else 0

/-- **A palette map compresses**: a matrix equal to `ιYᴴ M ιX` for a palette map `M` is a multiple of
the compression of a typed diagram, the form of `TypedRealization.Realizes`. -/
theorem IsPaletteMap.compress {X Y : Word (Letter R)} {M : Mat (fun _ : Letter R => q) X Y}
    (hM : IsPaletteMap emb M) {m n : Type} [Fintype m] [Fintype n]
    (ιX : Matrix (Index (fun _ : Letter R => q) X) n ℂ) (ιY : Matrix (Index (fun _ : Letter R => q) Y) m ℂ)
    {N : Matrix m n ℂ} (hN : N = ιYᴴ * M * ιX) :
    ∃ (F : Diagram (typedAlphabet R emb).Gen X Y) (c : ℂ),
      N = c • (ιYᴴ * (typedAlphabet R emb).read' F * ιX) := by
  obtain ⟨F, κ, live, read⟩ := hM
  refine ⟨F, κ⁻¹, ?_⟩
  rw [read, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ live, one_smul, hN]

end SymPlGH.Evaluation.Odd.Typed
