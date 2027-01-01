module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerChecks
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTablesProgram
public import SymPlGH.Evaluation.Odd.Phase.StepFourCorner
public import SymPlGH.Evaluation.Odd.Phase.BaseChange
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerProof

/-!
# The tables of Step 4 at a record input

See Section 15.

At a shaped input `x` with word of pieces `U`, two checking tuples `s_x`, `s_y` and the colour class map
`i ↦ (U_i, (s_x)_i, (s_y)_i)` (`VerShared.colourOf`), with corner projection `D`:

* `PhaseRecipe.Realizes.treeState`, `capState`, `treeScale`, `capScale`, `treeSpinor`, `capSpinor`,
  `pairOverlap`: the states of the realization condition chosen by `tree_spans`, `cap_spans` at the
  inputs whose densities are realized
  (zero at the other inputs), their scalars, the two products of block spinors and their overlap `ψ_Q^* ψ_P`.
* `CornerTablesAtL`: the compressed corner tables in a chart with entries in the record field, read into
  `L′` by `ι`, injective on the span of the actions of the cut members and of the block components.
* `PhysicalPhaseAt`: the physical identities of Step 4 at the input, at the member `e` of the slot orbit
  reached by the top label `g` of the tree: the block coordinates `γ_α` of `e α_g(v^* u) = ∑ γ_α 1_α` with
  `ζ_α(v^* u) = ∑ γ_α ζ_α(α_g⁻¹ 1_α)` (the reading carried to the member); identity with the matrix `M_0`,
  `D P Q D = ∑ conj(γ_α) 1_α M_0`; `γ = 0` when the overlap vanishes; the block multiples (a combination
  of the cut members acting as `∑ t_α 1_α M_0` has `t` a multiple of `conj γ` when `γ`, the overlap and
  `(ψ_P)_x`, `(ψ_Q)_y` are nonzero); the two densities nonzero when `γ` is.
* `stepFourTables_at`: **the tables of Step 4 at the input are correct for `ζ_α(v^* u)`**: the corner
  tables, the checking entries of the uncut members at `(s_x, s_x)`, `(s_y, s_y)`, `(s_x, s_y)`, the two
  spinor coordinates and the overlap. This assembles (a) the checking entries of cut members
  (`RealizationData.chkAt_cornerCut`), (b) the cut densities and `D P Q D` in the span of the cut members
  (`SpanningForIn` at the colour alphabet), (c) the system and its uniqueness
  (`Phase.blockMultiple_map`, `Phase.stepFourTables_of_corner`), (d) the zero case and (e) the target
  identity `∑ conj(c_α) ζ(1_α) = ζ(v^* u)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix sgn)
open SymPlGH.Evaluation.Odd.Phase (CornerCoords StepFourTables)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- Vectors over the record field read into `L′`. -/
def ιVec (P : PhaseRecipe R laws) (n : ℕ) : (Fin n → L.K) →ₛₗ[P.ι] (Fin n → P.L'.K) where
  toFun v e := P.ι (v e)
  map_add' v w := funext fun e => map_add P.ι (v e) (w e)
  map_smul' c v := funext fun e => map_mul P.ι c (v e)

/-! ## The states of the realization condition -/

namespace PhaseRecipe.Realizes

variable (Rl : P.Realizes V E)

open Classical in
/-- **The tree state of the realization condition**: at an input whose densities are realized
(`inputs`), the state chosen by
`tree_spans`; zero at every other input. -/
def treeState (x : ShapedInput R) : V.NMor [] (Rl.pieceWord x) :=
  if h : Rl.inputs x then
    ⟨Classical.choose (Rl.tree_spans x h), Rl.realization.dom_le _ _ (Classical.choose_spec (Rl.tree_spans x h)).1⟩
  else ⟨0, Submodule.zero_mem _⟩

open Classical in
/-- **The cup state of the realization condition**: at an input whose densities are realized, the
state chosen by `cap_spans`; zero at
every other input. -/
def capState (x : ShapedInput R) : V.NMor [] (Rl.pieceWord x) :=
  if h : Rl.inputs x then
    ⟨Classical.choose (Rl.cap_spans x h), Rl.realization.dom_le _ _ (Classical.choose_spec (Rl.cap_spans x h)).1⟩
  else ⟨0, Submodule.zero_mem _⟩

open Classical in
/-- The scalar of the tree state: the scalar chosen by `tree_spans` at an input whose densities are realized, zero at
every other input. -/
def treeScale (x : ShapedInput R) : P.L'.K :=
  if h : Rl.inputs x then Classical.choose (Classical.choose_spec (Rl.tree_spans x h)).2.2 else 0

open Classical in
/-- The scalar of the cup state: the scalar chosen by `cap_spans` at an input whose densities are realized, zero at
every other input. -/
def capScale (x : ShapedInput R) : P.L'.K :=
  if h : Rl.inputs x then Classical.choose (Classical.choose_spec (Rl.cap_spans x h)).2.2 else 0

/-- The first product of block spinors (`ψ_P`). -/
def treeSpinor (x : ShapedInput R) : WordIdx V.spin (Rl.pieceWord x) → P.L'.K := fun s =>
  listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 (wordIdxNats s)

/-- The second product of block spinors (`ψ_Q`). -/
def capSpinor (x : ShapedInput R) : WordIdx V.spin (Rl.pieceWord x) → P.L'.K := fun s =>
  listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 (wordIdxNats s)

/-- **The overlap** `ψ_Q^* ψ_P` of the two products. -/
def pairOverlap (x : ShapedInput R) : P.L'.K :=
  ∑ s, P.conj' (Rl.capSpinor x s) * Rl.treeSpinor x s

/-- On an input of the realisation, the tree state is the chosen spanning tree state. -/
theorem treeState_of (x : ShapedInput R) (hx : Rl.inputs x) :
    (Rl.treeState x).1 = Classical.choose (Rl.tree_spans x hx) := by
  simp only [treeState, hx, ↓reduceDIte]

/-- On an input of the realisation, the cap state is the chosen spanning cap state. -/
theorem capState_of (x : ShapedInput R) (hx : Rl.inputs x) :
    (Rl.capState x).1 = Classical.choose (Rl.cap_spans x hx) := by
  simp only [capState, hx, ↓reduceDIte]

/-- On an input of the realisation, the tree scale is the chosen scale of the spanning tree state.
-/
theorem treeScale_of (x : ShapedInput R) (hx : Rl.inputs x) :
    Rl.treeScale x = Classical.choose (Classical.choose_spec (Rl.tree_spans x hx)).2.2 := by
  simp only [treeScale, hx, ↓reduceDIte]

/-- On an input of the realisation, the cap scale is the chosen scale of the spanning cap state. -/
theorem capScale_of (x : ShapedInput R) (hx : Rl.inputs x) :
    Rl.capScale x = Classical.choose (Classical.choose_spec (Rl.cap_spans x hx)).2.2 := by
  simp only [capScale, hx, ↓reduceDIte]

/-- The tree state lies in the domain of the realisation. -/
theorem treeState_mem (x : ShapedInput R) : (Rl.treeState x).1 ∈ Rl.realization.dom [] (Rl.pieceWord x) := by
  by_cases hx : Rl.inputs x
  · rw [Rl.treeState_of x hx]
    exact (Classical.choose_spec (Rl.tree_spans x hx)).1
  · simp only [treeState, hx, ↓reduceDIte]
    exact Submodule.zero_mem _

/-- The cap state lies in the domain of the realisation. -/
theorem capState_mem (x : ShapedInput R) : (Rl.capState x).1 ∈ Rl.realization.dom [] (Rl.pieceWord x) := by
  by_cases hx : Rl.inputs x
  · rw [Rl.capState_of x hx]
    exact (Classical.choose_spec (Rl.cap_spans x hx)).1
  · simp only [capState, hx, ↓reduceDIte]
    exact Submodule.zero_mem _

/-- If the tree scale vanishes, the cut tree state of the input term is zero. -/
theorem treeScale_zero (x : ShapedInput R) (hx : Rl.inputs x) (h : Rl.treeScale x = 0) :
    V.stateDensity (Rl.pieceWord x)
      (ocast R rfl (Rl.pieceWord_base x).symm (termOf R laws x.tree x.treeLabels)) = 0 := by
  rw [Rl.treeScale_of x hx] at h
  exact (Classical.choose_spec (Classical.choose_spec (Rl.tree_spans x hx)).2.2).1 h

/-- If the cap scale vanishes, the cut cap state of the input term is zero. -/
theorem capScale_zero (x : ShapedInput R) (hx : Rl.inputs x) (h : Rl.capScale x = 0) :
    V.costateDensity (Rl.pieceWord x)
      (ocast R (Rl.pieceWord_base x).symm rfl (termOf R laws x.caps x.capLabels)) = 0 := by
  rw [Rl.capScale_of x hx] at h
  exact (Classical.choose_spec (Classical.choose_spec (Rl.cap_spans x hx)).2.2).1 h

/-- The fibre of the tree state is the tree scale times the graded density of the tree spinor. -/
theorem omega'_treeState (x : ShapedInput R) :
    Rl.realization.omega' [] (Rl.pieceWord x) (Rl.treeState x).1 =
      Rl.treeScale x • gradedDensity P.conj' (Rl.pieceWord x) (Rl.treeSpinor x) := by
  by_cases hx : Rl.inputs x
  · rw [Rl.treeState_of x hx, Rl.treeScale_of x hx]
    exact (Classical.choose_spec (Classical.choose_spec (Rl.tree_spans x hx)).2.2).2
  · simp only [treeState, treeScale, hx, ↓reduceDIte, zero_smul, map_zero]

/-- The fibre of the cap state is the cap scale times the graded density of the cap spinor. -/
theorem omega'_capState (x : ShapedInput R) :
    Rl.realization.omega' [] (Rl.pieceWord x) (Rl.capState x).1 =
      Rl.capScale x • gradedDensity P.conj' (Rl.pieceWord x) (Rl.capSpinor x) := by
  by_cases hx : Rl.inputs x
  · rw [Rl.capState_of x hx, Rl.capScale_of x hx]
    exact (Classical.choose_spec (Classical.choose_spec (Rl.cap_spans x hx)).2.2).2
  · simp only [capState, capScale, hx, ↓reduceDIte, zero_smul, map_zero]

/-- On an input, the action on the tree state is the cut of the transported tree term. -/
theorem act_treeState (x : ShapedInput R) (hx : Rl.inputs x) :
    act laws V.pass (Rl.pieceWord x) (Rl.treeState x).1 =
      V.stateDensity (Rl.pieceWord x)
        (ocast R rfl (Rl.pieceWord_base x).symm (termOf R laws x.tree x.treeLabels)) := by
  rw [Rl.treeState_of x hx]
  exact (Classical.choose_spec (Rl.tree_spans x hx)).2.1

/-- On an input, the action on the cap state is the cut of the transported cap term. -/
theorem act_capState (x : ShapedInput R) (hx : Rl.inputs x) :
    act laws V.pass (Rl.pieceWord x) (Rl.capState x).1 =
      V.costateDensity (Rl.pieceWord x)
        (ocast R (Rl.pieceWord_base x).symm rfl (termOf R laws x.caps x.capLabels)) := by
  rw [Rl.capState_of x hx]
  exact (Classical.choose_spec (Rl.cap_spans x hx)).2.1

end PhaseRecipe.Realizes

/-! ## Corner tables with a chart over the record field -/

/-- **The compressed corner tables in a chart over the record field** (Section 15):
an `L`-linear chart `φ` of the operators of the physical word with values in vectors of length `E` over
the record field, injective on the span of the actions of the cut members and of the block components,
read back on the corner by an `L′`-linear `Ψ` after `ι`, and the table of the chart rows read through
`ι`. -/
def CornerTablesAtL (Rz : PhaseRealization V P) {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf)) (bs : List (C → Bool))
    (U : List (Fin V.pieces)) (cls : Fin U.length → C) (D : V.NMor [] U)
    (Pst Qst : R.OMap (R.jflat V.base []) (R.jflat V.base U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (tab : (List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)) : Prop :=
  ∃ (n : ℕ) (φ : R.OMap (U.map V.base) (U.map V.base) →ₗ[L.K] (Fin n → L.K))
    (Ψ : (Fin n → P.L'.K) →ₗ[P.L'.K] SiteMatrix P.L'.K (pieceSites V.spin V.parity) [] U),
    (∀ f, Rz.CornerState U D f → Ψ (ιVec P n (φ (act laws V.pass U f))) = Rz.omega' [] U f) ∧
    (∀ X ∈ Submodule.span L.K
        (Set.range (fun j : Fin (cutMembers V gens bs U cls D).length =>
          act laws V.pass U (cutMembers V gens bs U cls D)[j]) ∪ Set.range Ms), φ X = 0 → X = 0) ∧
    tab = ((List.ofFn fun e : Fin n => List.ofFn fun j : Fin (cutMembers V gens bs U cls D).length =>
          P.ι (φ (act laws V.pass U (cutMembers V gens bs U cls D)[j]) e),
        List.ofFn fun e : Fin n => List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (act laws V.pass U Pst) e),
        List.ofFn fun e => P.ι (φ (act laws V.pass U Qst) e)))

/-- **The physical identities of the linear equations at a record input** (Lemmas 15.24 and 15.17), at the member of the
slot orbit of the verification component reached by the top label `g` of the tree state (the tree state is twisted by
`g`, the cup system by `g⁻¹`): block coordinates `γ_α` over the central idempotents `blockIdem` of the member, with
`ζ_α(v^* u) = ∑ γ_α ζ_α(α_g⁻¹ 1_α)`; `D P Q D = ∑ conj(γ_α) 1_α M_0` on the physical word; `γ = 0` when the overlap
vanishes; when `γ`, the overlap and the checking coordinates `(ψ_P)_x`, `(ψ_Q)_y` are nonzero, a combination of the cut
members acting as `∑_α t_α 1_α M_0` has `t` a multiple of `conj γ` (the trace comparison on `e`); and the two densities
are nonzero when `γ` is. -/
def PhysicalPhaseAt (Rl : P.Realizes V E) (gens : List (V.ColouredGen V.Colour V.colourLetter))
    (bs : List (V.Colour → Bool)) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) (x : ShapedInput R)
    (sx sy : WordIdx V.spin (Rl.pieceWord x)) (D : V.NMor [] (Rl.pieceWord x)) : Prop :=
  ∃ γ : Fin (a' + 1) → L.K,
    (∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i =
      ∑ α, γ α * ∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ blockIdem α) i) ∧
    act laws V.pass (Rl.pieceWord x) (V.cornerCut D (V.wordProd (Rl.treeState x) (Rl.capState x))).1 =
      ∑ α, R.conj (γ α) • cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D (blockIdem α) ∧
    (Rl.pairOverlap x = 0 → γ = 0) ∧
    (γ ≠ 0 → Rl.treeSpinor x sx ≠ 0 → Rl.capSpinor x sy ≠ 0 → Rl.pairOverlap x ≠ 0 →
      ∀ (z : Fin (cutMembers V gens bs (Rl.pieceWord x) (V.colourOf _ sx sy) D).length → L.K)
        (t : Fin (a' + 1) → L.K),
        ∑ j, z j • act laws V.pass (Rl.pieceWord x)
            (cutMembers V gens bs (Rl.pieceWord x) (V.colourOf _ sx sy) D)[j] =
          ∑ β, t β • cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D (blockIdem β) →
        ∃ κ : L.K, t = κ • fun β => R.conj (γ β)) ∧
    (γ ≠ 0 →
      V.stateDensity (Rl.pieceWord x)
          (ocast R rfl (Rl.pieceWord_base x).symm (termOf R laws x.tree x.treeLabels)) ≠ 0 ∧
        V.costateDensity (Rl.pieceWord x)
          (ocast R (Rl.pieceWord_base x).symm rfl (termOf R laws x.caps x.capLabels)) ≠ 0)

/-! ## Corner states of the realized domain -/

/-- Every exponent vector bounded by `N` is an exponent vector. -/
theorem mem_expVectors_of_le : ∀ {N t : ℕ} {n : Fin t → ℕ}, (∀ i, n i ≤ N) → n ∈ expVectors N t
  | _, 0, n, _ => by
    simp only [expVectors, List.mem_singleton]
    funext i
    exact i.elim0
  | N, t + 1, n, h => by
    simp only [expVectors, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨n 0, Nat.lt_succ_of_le (h 0), Fin.tail n, mem_expVectors_of_le fun i => h i.succ,
      Fin.cons_self_tail n⟩

namespace RealizationData

variable (D : RealizationData V P)

/-- **The corner projection lies in the realized domain** (Lemma 15.24: a rational combination of
structural states, `cornerFacts'`). -/
theorem corner_mem {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : V.NMor [] U)
    (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls)) : Dst.1 ∈ D.dom [] U := by
  by_cases hU : V.LiveWord U
  swap
  · rw [VerificationData.NMor.eq_zero_of_not_liveWord_tgt Dst hU]
    exact Submodule.zero_mem _
  obtain ⟨D', hω, ps, q, hs, he⟩ := VerificationData.cornerFacts' V U C cls hcls hU
  have : Dst = D' := VerificationData.NMor.ω_injective (hD.trans hω.symm)
  subst this
  rw [he]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hy
  exact Submodule.smul_mem _ _ (D.structural_mem (hs _ (List.of_mem_zip hpq).1).isStructural)

/-- **Cuts by the corner projection are corner states.** -/
theorem cornerState_cut {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : V.NMor [] U)
    (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls)) (m : V.NMor [] U) (hm : m.1 ∈ D.dom [] U) :
    D.toPhaseRealization.CornerState U Dst (V.cornerCut Dst m).1 := by
  refine ⟨D.cornerCut_mem (D.corner_mem cls hcls Dst hD) hm, V.cornerCut Dst m, rfl, ?_⟩
  apply VerificationData.NMor.ω_injective
  obtain ⟨X, hX⟩ := VerShared.exists_opCoords m.ω
  have h1 : VerificationData.NMor.ω (V.cornerCut Dst m) = V.opCoords U
      (V.classAverageOp U cls * X * V.classAverageOp U cls) := by
    rw [VerificationData.cornerCut, VerificationData.ω_wordProd (VerificationData.ω_wordProd hD hX) hD]
  change VerificationData.NMor.ω (V.wordProd (V.wordProd Dst (V.cornerCut Dst m)) Dst) = _
  rw [VerificationData.ω_wordProd (VerificationData.ω_wordProd hD h1) hD, h1]
  congr 1
  have hi := VerShared.classAverageOp_idem U cls hcls
  calc V.classAverageOp U cls * (V.classAverageOp U cls * X * V.classAverageOp U cls) *
        V.classAverageOp U cls
      = (V.classAverageOp U cls * V.classAverageOp U cls) * X *
          (V.classAverageOp U cls * V.classAverageOp U cls) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hi]

/-- The zero state is a corner state. -/
theorem cornerState_zero {U : List (Fin V.pieces)} (Dst : V.NMor [] U) :
    D.toPhaseRealization.CornerState U Dst 0 := by
  refine ⟨Submodule.zero_mem _, ⟨0, Submodule.zero_mem _⟩, rfl, ?_⟩
  apply VerificationData.NMor.ω_injective
  let z0 : V.NMor [] U := ⟨0, Submodule.zero_mem _⟩
  change VerificationData.NMor.ω (V.wordProd (V.wordProd Dst z0) Dst) = VerificationData.NMor.ω z0
  have h0 : VerificationData.NMor.ω z0 = V.opCoords U 0 := by
    have hz : V.opCoords U 0 = 0 := by ext y u; simp [VerShared.opCoords]
    rw [hz]
    change V.omega [] U (cplx 0) = 0
    rw [show cplx (0 : R.OMap (R.jflat V.base []) (R.jflat V.base U)) = 0 from by
      ext i j; simp [cplx]]
    exact map_zero _
  obtain ⟨Y, hY⟩ := VerShared.exists_opCoords Dst.ω
  rw [VerificationData.ω_wordProd (VerificationData.ω_wordProd hY h0) hY, h0]
  simp

/-- **The canonical placements of generators in the domain lie in the domain.** -/
theorem placement_mem {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word) (cls : Fin U.length → C)
    (nb : (Fin gens.length → ℕ) × (C → Bool)) (m : V.NMor [] U)
    (hm : V.canonicalPlacement U cls gens nb = some m) : m.1 ∈ D.dom [] U := by
  obtain ⟨n, b⟩ := nb
  unfold VerificationData.canonicalPlacement at hm
  simp only at hm
  split_ifs at hm with hc
  obtain ⟨φ, hφ, rfl⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨-, -, -, hstr⟩ :=
    VerificationData.routeMor_spec U _ _ φ (VerificationData.canonicalOrd_nodup cls b _ hc) hφ
  exact D.comp_mem _ _ (D.toPhaseRealization.hasBlocks_expState gens hgens _).1 (D.structural_mem hstr)

/-- The cut members of a word are the corner cuts of its members. -/
theorem cutMembers_eq {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf)) (bs : List (C → Bool))
    (cls : Fin U.length → C) (Dst : V.NMor [] U) :
    cutMembers V gens bs U cls Dst = (familyIndex gens.length U.length bs).map fun nb =>
      ((V.canonicalPlacement U cls gens nb).map fun m => (V.cornerCut Dst m).1).getD 0 := rfl

/-- **The cut members are corner states.** -/
theorem cutMembers_corner {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word) (bs : List (C → Bool)) (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : V.NMor [] U)
    (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls)) (j : Fin (cutMembers V gens bs U cls Dst).length) :
    D.toPhaseRealization.CornerState U Dst (cutMembers V gens bs U cls Dst)[j] := by
  have hmem := List.getElem_mem (l := cutMembers V gens bs U cls Dst) j.2
  generalize (cutMembers V gens bs U cls Dst)[j] = y at hmem ⊢
  rw [cutMembers_eq] at hmem
  obtain ⟨nb, -, hnb⟩ := List.mem_map.mp hmem
  rw [← hnb]
  cases h : V.canonicalPlacement U cls gens nb with
  | none => exact D.cornerState_zero Dst
  | some m => exact D.cornerState_cut cls hcls Dst hD m (D.placement_mem gens hgens cls _ m h)

/-- **The checking entries of the cut members are those of the uncut members** at tuples constant on the
classes (Lemma 15.24: for the fixed `x, y` the projections act trivially). -/
theorem ofFn_chkAt_cutMembers {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word) (bs : List (C → Bool)) (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : V.NMor [] U)
    (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls)) (s s' : WordIdx V.spin U)
    (hs : ∀ i j, cls i = cls j → (V.wordFun U s i).val = (V.wordFun U s j).val)
    (hs' : ∀ i j, cls i = cls j → (V.wordFun U s' i).val = (V.wordFun U s' j).val) :
    List.ofFn (fun j : Fin (cutMembers V gens bs U cls Dst).length =>
        chkAt s s' (D.omega' [] U (cutMembers V gens bs U cls Dst)[j])) =
      (familyIndex gens.length U.length bs).map fun nb =>
        checkEntry D.toPhaseRealization gens U cls nb s s' := by
  refine (List.ofFn_getElem_eq_map (cutMembers V gens bs U cls Dst)
    (fun y => chkAt s s' (D.omega' [] U y))).trans ?_
  rw [cutMembers_eq, List.map_map]
  refine List.map_congr_left fun nb _ => ?_
  simp only [Function.comp_apply]
  rw [checkEntry_eq_chkAt]
  cases h : V.canonicalPlacement U cls gens nb with
  | none => rfl
  | some m =>
    exact D.chkAt_cornerCut cls hcls s s' hs hs' Dst m hD (D.corner_mem cls hcls Dst hD)
      (D.placement_mem gens hgens cls nb m h)

/-- **The cuts of states of the domain lie in the span of the cut members** (Lemma 15.24 at the colour
alphabet, `SpanningForIn`), the family containing every transposition variant. -/
theorem mem_span_cutMembers {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf))
    (hsp : V.SpanningForIn (fun U => (D.dom [] U : Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))) gens)
    (bs : List (C → Bool)) (hbs : ∀ b, b ∈ bs) (cls : Fin U.length → C)
    (hcls' : ∀ i, letterOf (cls i) = U.get i) (Dst : V.NMor [] U)
    (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls)) (f : V.NMor [] U) (hf : f.1 ∈ D.dom [] U) :
    (V.cornerCut Dst f).1 ∈ Submodule.span L.K
      (Set.range fun j : Fin (cutMembers V gens bs U cls Dst).length => (cutMembers V gens bs U cls Dst)[j]) := by
  have hcls : ∀ i j, cls i = cls j → U.get i = U.get j := fun i j h => by rw [← hcls' i, ← hcls' j, h]
  obtain ⟨hmem, g, hg, hfix⟩ := D.cornerState_cut cls hcls Dst hD f hf
  have hge : g = V.cornerCut Dst f := Subtype.ext hg
  subst hge
  have h := hsp.2 U cls hcls' Dst (V.cornerCut Dst f) hD hfix hmem
  refine Submodule.span_mono ?_ h
  rintro _ ⟨m, ⟨n, b, hn, hm⟩, rfl⟩
  have hnb : (n, b) ∈ familyIndex gens.length U.length bs :=
    List.mem_flatMap.mpr ⟨n, mem_expVectors_of_le hn, List.mem_map.mpr ⟨b, hbs b, rfl⟩⟩
  have hin : (V.cornerCut Dst m).1 ∈ cutMembers V gens bs U cls Dst :=
    List.mem_map.mpr ⟨(n, b), hnb, by simp [hm]⟩
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hin
  exact ⟨⟨j, hj⟩, hjeq⟩

end RealizationData

/-! ## The tables of Step 4 at a record input -/

/-- **The tables of Step 4 at a record input are correct for `ζ_α(v^* u)`** (Section 15): at an
input of the realization (`inputs`), the corner tables in a chart over the record field, the
checking entries of the members of the canonical family at `(s_x, s_x)`, `(s_y, s_y)`, `(s_x, s_y)`, the coordinates `(ψ_P)_x`, `(ψ_Q)_y` and
the overlap `ψ_Q^* ψ_P`, under the physical identities of Step 4 at the input, the spanning family at the
colour alphabet inside the realized domain and the realization being algebraic. -/
theorem stepFourTables_at (D : RealizationData V P) (Rl : P.Realizes V E)
    (hRl : Rl.realization = D.toPhaseRealization) (gens : List (V.ColouredGen V.Colour V.colourLetter))
    (hsp : V.SpanningForIn (fun U => (D.dom [] U : Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))) gens)
    (bs : List (V.Colour → Bool)) (hbs : ∀ b, b ∈ bs) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K)
    (x : ShapedInput R) (hin : Rl.inputs x) (sx sy : WordIdx V.spin (Rl.pieceWord x))
    (Dst : V.NMor [] (Rl.pieceWord x)) (hD : Dst.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf _ sx sy)))
    (tab : (List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K))
    (htab : CornerTablesAtL Rl.realization gens bs (Rl.pieceWord x) (V.colourOf _ sx sy) Dst
      (V.cornerCut Dst (Rl.treeState x)).1 (V.cornerCut Dst (Rl.capState x)).1
      (fun α => cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) Dst (blockIdem α)) tab)
    (hphys : PhysicalPhaseAt Rl gens bs blockIdem x sx sy Dst)
    (hx : Rl.treeSpinor x sx ≠ 0) (hy : Rl.capSpinor x sy ≠ 0) :
    StepFourTables P.L'.toValueCodecPresentation P.conj' a'
      (fun α => P.ι (∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ blockIdem α) i))
      (tab.1, (tab.2,
        (((familyIndex gens.length (Rl.pieceWord x).length bs).map fun nb =>
            checkEntry D.toPhaseRealization gens _ (V.colourOf _ sx sy) nb sx sx,
          ((familyIndex gens.length (Rl.pieceWord x).length bs).map fun nb =>
              checkEntry D.toPhaseRealization gens _ (V.colourOf _ sx sy) nb sy sy,
            (familyIndex gens.length (Rl.pieceWord x).length bs).map fun nb =>
              checkEntry D.toPhaseRealization gens _ (V.colourOf _ sx sy) nb sx sy)),
          (Rl.treeSpinor x sx, (Rl.capSpinor x sy, Rl.pairOverlap x)))))
      (P.ι (∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i)) := by
  classical
  have hcls : ∀ i j, (V.colourOf (Rl.pieceWord x) sx sy) i = (V.colourOf (Rl.pieceWord x) sx sy) j → (Rl.pieceWord x).get i = (Rl.pieceWord x).get j := fun i j h => (V.colourOf_const (Rl.pieceWord x) sx sy i j h).1
  have hsx : ∀ i j, (V.colourOf (Rl.pieceWord x) sx sy) i = (V.colourOf (Rl.pieceWord x) sx sy) j → (V.wordFun (Rl.pieceWord x) sx i).val = (V.wordFun (Rl.pieceWord x) sx j).val :=
    fun i j h => (V.colourOf_const (Rl.pieceWord x) sx sy i j h).2.1
  have hsy : ∀ i j, (V.colourOf (Rl.pieceWord x) sx sy) i = (V.colourOf (Rl.pieceWord x) sx sy) j → (V.wordFun (Rl.pieceWord x) sy i).val = (V.wordFun (Rl.pieceWord x) sy j).val :=
    fun i j h => (V.colourOf_const (Rl.pieceWord x) sx sy i j h).2.2
  have hgens := hsp.1
  have hDd := D.corner_mem (V.colourOf (Rl.pieceWord x) sx sy) hcls Dst hD
  have hyP : (Rl.treeState x).1 ∈ D.dom [] (Rl.pieceWord x) := by
    have := Rl.treeState_mem x
    rw [hRl] at this
    exact this
  have hyQ : (Rl.capState x).1 ∈ D.dom [] (Rl.pieceWord x) := by
    have := Rl.capState_mem x
    rw [hRl] at this
    exact this
  have hωP : D.omega' [] (Rl.pieceWord x) (Rl.treeState x).1 =
      Rl.treeScale x • gradedDensity P.conj' (Rl.pieceWord x) (Rl.treeSpinor x) := by
    have := Rl.omega'_treeState x
    rw [hRl] at this
    exact this
  have hωQ : D.omega' [] (Rl.pieceWord x) (Rl.capState x).1 =
      Rl.capScale x • gradedDensity P.conj' (Rl.pieceWord x) (Rl.capSpinor x) := by
    have := Rl.omega'_capState x
    rw [hRl] at this
    exact this
  rw [hRl] at htab
  obtain ⟨γ, hζ, hPQ, h0, hblk, hnz⟩ := hphys
  obtain ⟨n, φ, Ψ, hread, hinj, rfl⟩ := htab
  let CC : CornerCoords P.ι (D.toPhaseRealization.CornerState (Rl.pieceWord x) Dst) (D.omega' [] (Rl.pieceWord x)) :=
    ⟨n, (ιVec P n).comp (φ.comp (V.actLin (Rl.pieceWord x))), Ψ, fun f hf => hread f hf⟩
  let Ms := fun α => cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) Dst (blockIdem α)
  let a := fun j : Fin (cutMembers V gens bs (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst).length => (cutMembers V gens bs (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst)[j]
  have ha : ∀ j, D.toPhaseRealization.CornerState (Rl.pieceWord x) Dst (a j) :=
    D.cutMembers_corner gens hgens bs (V.colourOf (Rl.pieceWord x) sx sy) hcls Dst hD
  have hconj : ∀ g : L.K, P.conj' (P.ι (R.conj g)) = P.ι g := fun g =>
    D.j_injective (by rw [D.j_conj, D.j_ι, D.j_ι, laws.conj_embedding]; simp)
  have hμ : (fun β => P.ι (R.conj (γ β))) ≠ 0 → Rl.treeScale x ≠ 0 ∧ Rl.capScale x ≠ 0 := by
    intro hc
    have hγ : γ ≠ 0 := fun h => hc (funext fun β => by simp [h])
    obtain ⟨h1, h2⟩ := hnz hγ
    exact ⟨fun h => h1 (Rl.treeScale_zero x hin h), fun h => h2 (Rl.capScale_zero x hin h)⟩
  have hP : chkAt sx sx (D.omega' [] (Rl.pieceWord x) (V.cornerCut Dst (Rl.treeState x)).1) =
      Rl.treeScale x * (Rl.treeSpinor x sx * P.conj' (Rl.treeSpinor x sx)) := by
    rw [D.chkAt_cornerCut (V.colourOf (Rl.pieceWord x) sx sy) hcls sx sx hsx hsx Dst _ hD hDd hyP, hωP, map_smul,
      chkAt_gradedDensity, smul_eq_mul]
  have hQ : chkAt sy sy (D.omega' [] (Rl.pieceWord x) (V.cornerCut Dst (Rl.capState x)).1) =
      Rl.capScale x * (Rl.capSpinor x sy * P.conj' (Rl.capSpinor x sy)) := by
    rw [D.chkAt_cornerCut (V.colourOf (Rl.pieceWord x) sx sy) hcls sy sy hsy hsy Dst _ hD hDd hyQ, hωQ, map_smul,
      chkAt_gradedDensity, smul_eq_mul]
  have hZ : CC.Φ (V.cornerCut Dst (V.wordProd (Rl.treeState x) (Rl.capState x))).1 =
      ∑ β, P.ι (R.conj (γ β)) • ιVec P n (φ (Ms β)) := by
    change ιVec P n (φ (act laws V.pass (Rl.pieceWord x) _)) = _
    rw [hPQ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, map_smulₛₗ]
  have hprod : chkAt sx sy (D.omega' [] (Rl.pieceWord x) (V.wordProd (Rl.treeState x) (Rl.capState x)).1) =
      ∑ s, (Rl.treeScale x * (Rl.treeSpinor x sx * P.conj' (Rl.treeSpinor x s))) *
        (Rl.capScale x * (Rl.capSpinor x s * P.conj' (Rl.capSpinor x sy))) := by
    change opOfK (D.omega' [] (Rl.pieceWord x) (V.wordProd (Rl.treeState x) (Rl.capState x)).1) sx sy = _
    rw [D.opOfK_wordProd hyP hyQ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [opOfK]
    rw [hωP, hωQ, map_smul, map_smul, chkAt_gradedDensity, chkAt_gradedDensity, smul_eq_mul, smul_eq_mul]
  have hZxy : chkAt sx sy (D.omega' [] (Rl.pieceWord x) (V.cornerCut Dst (V.wordProd (Rl.treeState x) (Rl.capState x))).1) =
      Rl.treeScale x * Rl.capScale x * Rl.treeSpinor x sx * P.conj' (Rl.pairOverlap x) *
        P.conj' (Rl.capSpinor x sy) := by
    rw [D.chkAt_cornerCut (V.colourOf (Rl.pieceWord x) sx sy) hcls sx sy hsx hsy Dst _ hD hDd (D.wordProd_mem hyP hyQ), hprod]
    unfold PhaseRecipe.Realizes.pairOverlap
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, D.conj'_conj']
    ring
  have hblock : (fun β => P.ι (R.conj (γ β))) ≠ 0 → Rl.pairOverlap x ≠ 0 → ∀ (z : Fin (cutMembers V gens bs (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst).length → P.L'.K)
      (t : Fin (a' + 1) → P.L'.K), ∑ j, z j • CC.Φ (a j) = ∑ β, t β • ιVec P n (φ (Ms β)) →
        ∃ κ : P.L'.K, t = κ • fun β => P.ι (R.conj (γ β)) := by
    intro hc hov z t hzt
    have hγ : γ ≠ 0 := fun h => hc (funext fun β => by simp [h])
    have hK : ∀ (z : Fin (cutMembers V gens bs (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst).length → L.K) (t : Fin (a' + 1) → L.K),
        ∑ j, z j • (fun e => φ (act laws V.pass (Rl.pieceWord x) (a j)) e) = ∑ β, t β • (fun e => φ (Ms β) e) →
        ∃ κ : L.K, t = κ • fun β => R.conj (γ β) := by
      intro z t h
      apply hblk hγ hx hy hov z t
      have hX : (∑ j, z j • act laws V.pass (Rl.pieceWord x) (a j) - ∑ β, t β • Ms β) ∈ Submodule.span L.K
          (Set.range (fun j : Fin (cutMembers V gens bs (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst).length =>
            act laws V.pass (Rl.pieceWord x) (cutMembers V gens bs (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst)[j]) ∪ Set.range Ms) :=
        Submodule.sub_mem _
          (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
            (Submodule.subset_span (Or.inl ⟨j, rfl⟩)))
          (Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _
            (Submodule.subset_span (Or.inr ⟨β, rfl⟩)))
      have h' := hinj _ hX (by
        rw [map_sub, map_sum, map_sum]
        simp only [map_smul]
        exact sub_eq_zero.mpr h)
      exact sub_eq_zero.mp h'
    exact Phase.blockMultiple_map P.ι (fun j e => φ (act laws V.pass (Rl.pieceWord x) (a j)) e)
      (fun β e => φ (Ms β) e) (fun β => R.conj (γ β)) hK z t hzt
  have h0' : Rl.pairOverlap x = 0 → (fun β => P.ι (R.conj (γ β))) = 0 := by
    intro h
    rw [h0 h]
    funext β
    simp
  have he : ∑ α, P.conj' (P.ι (R.conj (γ α))) *
      P.ι (∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ blockIdem α) i) =
      P.ι (∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i) := by
    simp only [hconj, ← map_mul, ← map_sum]
    rw [hζ]
  let _ : Module P.L'.toValueCodecPresentation.K
      (SiteMatrix P.L'.K (pieceSites V.spin V.parity) [] (Rl.pieceWord x)) :=
    inferInstanceAs (Module P.L'.K _)
  have key := Phase.stepFourTables_of_corner (P := P.L'.toValueCodecPresentation) P.conj' CC a ha
    (chkAt sx sx) (chkAt sy sy) (chkAt sx sy)
    (V.cornerCut Dst (Rl.treeState x)).1 (V.cornerCut Dst (Rl.capState x)).1
    (V.cornerCut Dst (V.wordProd (Rl.treeState x) (Rl.capState x))).1
    (D.cornerState_cut (V.colourOf (Rl.pieceWord x) sx sy) hcls Dst hD _ (D.wordProd_mem hyP hyQ))
    (D.mem_span_cutMembers gens hsp bs hbs (V.colourOf (Rl.pieceWord x) sx sy) (fun i => rfl) Dst hD _ hyP)
    (D.mem_span_cutMembers gens hsp bs hbs (V.colourOf (Rl.pieceWord x) sx sy) (fun i => rfl) Dst hD _ hyQ)
    (D.mem_span_cutMembers gens hsp bs hbs (V.colourOf (Rl.pieceWord x) sx sy) (fun i => rfl) Dst hD _ (D.wordProd_mem hyP hyQ))
    (fun β => ιVec P n (φ (Ms β))) (fun β => P.ι (R.conj (γ β)))
    (fun α => P.ι (∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ blockIdem α) i))
    (Rl.treeSpinor x sx) (Rl.capSpinor x sy) (Rl.pairOverlap x) (Rl.treeScale x) (Rl.capScale x)
    (P.ι (∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i)) hx hy
    hμ hP hQ hZ hZxy hblock h0' he
  have hB1 := D.ofFn_chkAt_cutMembers gens hgens bs (V.colourOf (Rl.pieceWord x) sx sy) hcls Dst hD sx sx hsx hsx
  have hB2 := D.ofFn_chkAt_cutMembers gens hgens bs (V.colourOf (Rl.pieceWord x) sx sy) hcls Dst hD sy sy hsy hsy
  have hB3 := D.ofFn_chkAt_cutMembers gens hgens bs (V.colourOf (Rl.pieceWord x) sx sy) hcls Dst hD sx sy hsx hsy
  obtain ⟨J, E', A, M, P0, Q0, Bxx, Byy, Bxy, ψP', ψQ', ov', c', μP', μQ', htabs, rest⟩ := key
  refine ⟨J, E', A, M, P0, Q0, Bxx, Byy, Bxy, ψP', ψQ', ov', c', μP', μQ', ?_, rest⟩
  rw [← htabs]
  unfold Phase.Solve.tablesOf
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext hB1.symm (Prod.ext hB2.symm hB3.symm)) rfl))

end SymPlGH.Evaluation.Odd.Record
