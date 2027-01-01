module

public import SymPlGH.Evaluation.Odd.Record.PhaseTablesProgram
public import SymPlGH.Evaluation.Odd.Record.JoinLabelsAt
public import SymPlGH.Evaluation.Odd.Record.PhysicalPhaseMember
public import SymPlGH.Evaluation.Odd.Record.GapOuter
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The physical identities and the tables of Step 4 at a member

See Section 15.

At a member `C` of the phase calculation with a realization `Rl` of the realization condition, the
cut members `ms` of the canonical family,
a shaped input `x` with word of pieces `U`, two checking tuples `s_x`, `s_y` and a corner projection `D` of the colour
class map:

* `PhaseComp.Realizes.treeScale`, `capScale` and the laws of the two states of the realization
  condition: realized and read as the scaled
  graded densities of the two products (they act as the two compressed densities, `Realizes.act_treeState`,
  `Realizes.act_capState`).
* `PhaseComp.Realization.wordProd_mem`: the realized subcategory is closed under the product of states.
* `PhaseComp.PhysicalPhaseAt`: the physical identities of Step 4 at the input: block coordinates `γ_α` with
  `ζ_α(v^* u) = ∑ γ_α ζ_α(α_g⁻¹ 1_α)`; `D P Q D = ∑ conj(γ_α) 1_α M_0` on the physical word; `γ = 0` when the overlap
  vanishes; the block multiples; the two densities nonzero when `γ` is.
* `PhaseComp.physicalPhaseAt_of`: **the physical identities** from the action laws at the member, the selection of the
  pieces by the tree state, the trace comparison weighted by a central element and the corner projection fixing the
  checking entry of the product of the two states.
* `PhaseComp.stepFourTables_at`: **the tables of Step 4 at the input are correct for `ζ_α(v^* u)`**, from the corner
  tables and the physical identities, the cut members being corner states spanning the cuts of the realized states and
  the corner projection fixing the checking entries.
* `PhaseComp.physPhaseProgram_of_cornerTables`: **the program of Lemma 15.24 on the read inputs of one top label** from
  the tables program.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits PhysPhaseProgram physTreeCoefficient
  CornerCoords StepFourTables)
open RecordDatum PhaseMember
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {P : PhaseRecipe R laws}
  {E : TreeEncoding P}

/-! ## The states of the realization condition -/

namespace Realizes

variable (Rl : C.Realizes P E)

open Classical in
/-- The scalar of the tree state: the scalar chosen by `tree_spans` at an input of the realization, zero at every
other input. -/
def treeScale (x : ShapedInput R) : P.L'.K :=
  if h : Rl.inputs x then Classical.choose (Classical.choose_spec (Rl.tree_spans x h)).2.2 else 0

open Classical in
/-- The scalar of the cup state: the scalar chosen by `cap_spans` at an input of the realization, zero at every other
input. -/
def capScale (x : ShapedInput R) : P.L'.K :=
  if h : Rl.inputs x then Classical.choose (Classical.choose_spec (Rl.cap_spans x h)).2.2 else 0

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
    C.stateDensity (Rl.pieceWord x) (ocast R rfl (Rl.input_base hx).symm (termOf R laws x.tree x.treeLabels)) =
      0 := by
  rw [Rl.treeScale_of x hx] at h
  exact (Classical.choose_spec (Classical.choose_spec (Rl.tree_spans x hx)).2.2).1 h

/-- If the cap scale vanishes, the cut cap state of the input term is zero. -/
theorem capScale_zero (x : ShapedInput R) (hx : Rl.inputs x) (h : Rl.capScale x = 0) :
    C.costateDensity (Rl.pieceWord x) (ocast R (Rl.input_base hx).symm rfl (termOf R laws x.caps x.capLabels)) =
      0 := by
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

end Realizes

/-! ## The realized subcategory is closed under the product of states -/

namespace Realization

variable (Rz : C.Realization P)

/-- The letter carried left past a word is realized. -/
theorem moveLeft_mem (a : Fin V.pieces) : ∀ U W : List (Fin V.pieces),
    (NMor.moveLeft C a U W).1 ∈ Rz.dom (U ++ a :: W) (a :: (U ++ W))
  | [], W => Rz.id_mem (a :: W)
  | b :: U, W => Rz.comp_mem _ _ (Rz.tensor_mem _ _ (Rz.id_mem [b]) (moveLeft_mem a U W))
      (Rz.tensor_mem _ _ (Rz.symm_mem b a) (Rz.id_mem (U ++ W)))

/-- The product of the neutral algebra of a word is realized. -/
theorem wordMul_mem : ∀ U : List (Fin V.pieces), (NMor.wordMul C U).1 ∈ Rz.dom (U ++ U) U
  | [] => Rz.id_mem []
  | a :: U => Rz.comp_mem _ _ (Rz.tensor_mem _ _ (Rz.id_mem [a]) (Rz.moveLeft_mem a U U))
      (Rz.tensor_mem _ _ (Rz.mul_mem a) (wordMul_mem U))

/-- **The product of two realized states is realized.** -/
theorem wordProd_mem {U : List (Fin V.pieces)} {p q : C.NMor [] U} (hp : p.1 ∈ Rz.dom [] U)
    (hq : q.1 ∈ Rz.dom [] U) : (wordProd p q).1 ∈ Rz.dom [] U :=
  Rz.comp_mem _ _ (Rz.tensor_mem _ _ hp hq) (Rz.wordMul_mem U)

/-- The cut of a realized state by a realized state is realized. -/
theorem cornerCut_mem {U : List (Fin V.pieces)} {D g : C.NMor [] U} (hD : D.1 ∈ Rz.dom [] U)
    (hg : g.1 ∈ Rz.dom [] U) : (cornerCut D g).1 ∈ Rz.dom [] U :=
  Rz.wordProd_mem (Rz.wordProd_mem hD hg) hD

end Realization

/-! ## The physical identities of Step 4 -/

/-- **The physical identities of the linear equations at an input** (Lemma 15.24), at the member: block coordinates
`γ_α` over the central idempotents `blockIdem` with
`ζ_α(v^* u) = ∑ γ_α ζ_α(α_g⁻¹ 1_α)` for the top label `g` of the tree; `D P Q D = ∑ conj(γ_α) 1_α M_0` on the physical
word; `γ = 0` when the overlap vanishes; when `γ`, the overlap and the checking coordinates `(ψ_P)_x`, `(ψ_Q)_y` are
nonzero, a combination of the cut members acting as `∑_α t_α 1_α M_0` has `t` a multiple of `conj γ`; and the two
densities are nonzero when `γ` is. -/
def PhysicalPhaseAt (Rl : C.Realizes P E) (ms : CutMembersFn C) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K)
    (x : ShapedInput R) (hdx : P.dom x) (sx sy : WordIdx V.spin (Rl.pieceWord x)) (D : C.NMor [] (Rl.pieceWord x)) :
    Prop :=
  ∃ γ : Fin (a' + 1) → L.K,
    (∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i =
      ∑ α, γ α * ∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ blockIdem α) i) ∧
    A.act (Rl.pieceWord x) (cornerCut D (wordProd (Rl.treeState x) (Rl.capState x))).1 =
      ∑ α, R.conj (γ α) • C.cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x hdx) D (blockIdem α) ∧
    (Rl.pairOverlap x = 0 → γ = 0) ∧
    (γ ≠ 0 → Rl.treeSpinor x sx ≠ 0 → Rl.capSpinor x sy ≠ 0 → Rl.pairOverlap x ≠ 0 →
      ∀ (z : Fin (ms (Rl.pieceWord x) (V.colourOf _ sx sy) D).length → L.K) (t : Fin (a' + 1) → L.K),
        ∑ j, z j • A.act (Rl.pieceWord x) (ms (Rl.pieceWord x) (V.colourOf _ sx sy) D)[j] =
          ∑ β, t β • C.cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x hdx) D (blockIdem β) →
        ∃ κ : L.K, t = κ • fun β => R.conj (γ β)) ∧
    (γ ≠ 0 →
      C.stateDensity (Rl.pieceWord x)
          (ocast R rfl (Rl.pieceWord_base x hdx).symm (termOf R laws x.tree x.treeLabels)) ≠ 0 ∧
        C.costateDensity (Rl.pieceWord x)
          (ocast R (Rl.pieceWord_base x hdx).symm rfl (termOf R laws x.caps x.capLabels)) ≠ 0)

/-- **The central coefficient of the two trees of a gated input and its density data at the unit**
(Section 15), at the member: the tree term twisted by the top label `g` and the cup system by `g⁻¹`, their closed
composite `L_γ ⊗ 1`, the selection of the pieces by the tree and the self-adjoint projection onto them. -/
theorem densityData_of_gate (C : PhaseComp A) (x : ShapedInput R) (hx : x.gate) (U : List (Fin V.pieces))
    (hU : U.map V.base = x.word) {a' : ℕ} {blockIdem : Fin (a' + 1) → R.Reg → L.K} (hb : BlockIdems C.comp blockIdem)
    (hsel : ocomp laws (pieceProj laws V.reader C.comp U)
        (ocut R C.comp (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels))) =
      ocut R C.comp (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels))) :
    R.IsCentral (R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels) ∧
      DensityData (R.topLabel x.tree x.treeLabels) C.comp (R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels)
        (atUnit (R.regAlgebra laws) (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels)))
        (atUnit (R.regAlgebra laws) (ocast R hU.symm rfl (termOf R laws x.caps x.capLabels)))
        (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U)) := by
  have hcent : R.IsCentral (R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels) := by
    have hL := R.leftMul_eq_of_twisted laws _ _
      (R.shapedCoeff_twisted laws x.tree x.caps x.treeLabels x.capLabels)
    rw [hx.2, laws.slotAction_one, Matrix.mul_one] at hL
    exact hL
  have hg' : R.topLabel x.caps x.capLabels = (R.topLabel x.tree x.treeLabels)⁻¹ :=
    eq_inv_of_mul_eq_one_left hx.2
  refine ⟨hcent, hb.prod_e_e, hb.star_e, ?_, ?_, ?_, ?_, ?_⟩
  · exact twist_ocast_out _ _ _ (fun y => R.term_twistedLeft laws x.tree x.treeLabels y)
  · have := twist_ocast_in hU.symm (termOf R laws x.caps x.capLabels)
      (R.topLabel x.caps x.capLabels) (fun y => R.term_twistedLeft laws x.caps x.capLabels y)
    rw [hg'] at this
    exact this
  · rw [closed_ocast]
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    have := R.shapedX_apply laws x.tree x.caps x.treeLabels x.capLabels i j
    change R.shapedX laws x.tree x.caps x.treeLabels x.capLabels (i, ()) (j, ()) = _
    rw [this]
    simp [lc, Matrix.kroneckerMap_apply, leftMul_apply]
  · have := congrArg (atUnit (R.regAlgebra laws)) hsel
    rw [atU_ocomp, atU_ocut] at this
    exact this
  · rw [← atUnit_oadj, V.oadj_pieceProj_at C.comp_central C.comp_star U]

/-- **The pairing of two actual states is a scalar at the member** (Section 15): the trace of its cut by each block
idempotent is a common multiple of the trace of the block idempotent. -/
theorem exists_trace_pairing (hA : A.Laws) {a' : ℕ} {blockIdem : Fin (a' + 1) → R.Reg → L.K}
    (hb : BlockIdems C.comp blockIdem) {U : List (Fin V.pieces)} (y₁ y₂ : C.NMor [] U) :
    ∃ κ : L.K, ∀ β,
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R (blockIdem β) (ocomp laws (oadj laws y₁.1) y₂.1))) =
        κ * Matrix.trace (lc Unit (blockIdem β)) := by
  obtain ⟨κ, hκ⟩ := C.unit_scalar _ (C.comp_mem y₂.1 (oadj laws y₁.1) y₂.2 (C.adj_mem y₁.1 y₁.2))
  refine ⟨κ, fun β => ?_⟩
  have e1 : ocut R (blockIdem β) (ocomp laws (oadj laws y₁.1) y₂.1) =
      κ • ocast R A.nw_nil.symm A.nw_nil.symm (ocut R (blockIdem β) (ocut R C.comp (oid laws []))) := by
    rw [hκ, PhaseMember.ocut_smul, hA.projWord_nil, ocut_ocast, ocut_ocast]
  have e2 : atUnit (R.regAlgebra laws) (ocut R (blockIdem β) (ocut R C.comp (oid laws []))) =
      lc Unit (blockIdem β) * lc Unit C.comp := by
    rw [atU_ocut, atU_ocut, oid_eq_leftExtend, atUnit_leftExtend, Matrix.mul_one]
  have e3 : atUnit (R.regAlgebra laws)
      (κ • ocast R A.nw_nil.symm A.nw_nil.symm (ocut R (blockIdem β) (ocut R C.comp (oid laws [])))) =
      κ • atUnit (R.regAlgebra laws)
        (ocast R A.nw_nil.symm A.nw_nil.symm (ocut R (blockIdem β) (ocut R C.comp (oid laws [])))) :=
    map_smul (atUnitLin laws (A.nw [])) κ _
  rw [e1, e3, Matrix.trace_smul, smul_eq_mul, trace_atUnit_ocast, e2, lc_mul laws,
    (isCentral_iff_prod' _).mp (hb.central β), hb.prod_e_block]

/-- **The physical identities of Step 4 at a gated input of the realization** (Section 15), at the
member with `ζ_α(α_g⁻¹ e) = 1` for the top label `g` of the tree: from the product of states
acting by composition, the action faithful and bimodular on the actual states of the word, the selection of the pieces
by the tree state cut at the member, the trace comparison weighted by a central element, the realization multiplicative
on the product of states, the cut members actual, and the corner projection fixing the checking entry at `(s_x, s_y)`
of the product of the two states of the realization condition. -/
theorem physicalPhaseAt_of (hA : A.Laws) (Rl : C.Realizes P E) (ms : CutMembersFn C) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) (hb : BlockIdems C.comp blockIdem)
    (x : ShapedInput R) (hx : x.gate) (hin : Rl.inputs x) (sx sy : WordIdx V.spin (Rl.pieceWord x))
    (Dst : C.NMor [] (Rl.pieceWord x))
    (hread : ∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ C.comp) i = 1)
    (hconj2 : ∀ c, P.conj' (P.conj' c) = c)
    (hmul : ∀ p q : C.NMor [] (Rl.pieceWord x), A.act (Rl.pieceWord x) (wordProd p q).1 =
      ocomp laws (A.act (Rl.pieceWord x) p.1) (A.act (Rl.pieceWord x) q.1))
    (hfaith : ∀ p : C.NMor [] (Rl.pieceWord x), A.act (Rl.pieceWord x) p.1 = 0 → p.1 = 0)
    (hbim : ∀ y ∈ C.actual [] (Rl.pieceWord x), R.OBimod laws (A.act (Rl.pieceWord x) y))
    (hsel : ocomp laws (pieceProj laws V.reader C.comp (Rl.pieceWord x))
        (ocut R C.comp (ocast R rfl (Rl.input_base hin).symm (termOf R laws x.tree x.treeLabels))) =
      ocut R C.comp (ocast R rfl (Rl.input_base hin).symm (termOf R laws x.tree x.treeLabels)))
    (htr : ∀ z : R.Reg → L.K, R.IsCentral z → ∀ y₁ ∈ C.actual [] (Rl.pieceWord x),
      ∀ y₂ ∈ C.actual [] (Rl.pieceWord x),
        Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (A.act (Rl.pieceWord x) y₁))
          (ocut R z (A.act (Rl.pieceWord x) y₂)))) =
        Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (oadj laws y₁) y₂))))
    (hωmul : ∀ p q : C.NMor [] (Rl.pieceWord x), p.1 ∈ Rl.realization.dom [] (Rl.pieceWord x) →
      q.1 ∈ Rl.realization.dom [] (Rl.pieceWord x) →
        opOfK (Rl.realization.omega' [] (Rl.pieceWord x) (wordProd p q).1) =
          opOfK (Rl.realization.omega' [] (Rl.pieceWord x) p.1) * opOfK (Rl.realization.omega' [] (Rl.pieceWord x) q.1))
    (hmemA : ∀ m ∈ ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst, m ∈ C.actual [] (Rl.pieceWord x))
    (hxy : chkAt sx sy (Rl.realization.omega' [] (Rl.pieceWord x)
        (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).1) =
      chkAt sx sy (Rl.realization.omega' [] (Rl.pieceWord x) (wordProd (Rl.treeState x) (Rl.capState x)).1)) :
    PhysicalPhaseAt Rl ms blockIdem x (Rl.inputs_dom x hin) sx sy Dst := by
  classical
  obtain ⟨hcent, hdd⟩ := densityData_of_gate C x hx (Rl.pieceWord x) (Rl.input_base hin) hb hsel
  set g := R.topLabel x.tree x.treeLabels with hg
  set u' := ocast R rfl (Rl.input_base hin).symm (termOf R laws x.tree x.treeLabels) with hu'
  set c' := ocast R (Rl.input_base hin).symm rfl (termOf R laws x.caps x.capLabels) with hc'
  set W := WordIdx R.letterDim ((Rl.pieceWord x).map V.base) with hWdef
  set Pr := atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) with hPr
  -- the corner projection at the unit
  have hbD := hbim Dst.1 Dst.2
  have hAc : ∀ y, lc W y * atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) Dst.1) =
      atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) Dst.1) * lc W y :=
    fun y => by unfold lc; rw [← R.leftMulR_eq laws]; exact hbD.2.1 y
  have hEP : lc W C.comp * Pr = Pr := by
    rw [hPr]
    unfold pieceProj
    rw [atU_ocut, ← Matrix.mul_assoc, lc_mul laws, C.comp_idem]
  -- the two densities at the unit
  have hPd : ∀ t : R.OMap [] ((Rl.pieceWord x).map V.base),
      atUnit (R.regAlgebra laws) (C.stateDensity (Rl.pieceWord x) t) =
        Pr * (lc W C.comp * (atUnit (R.regAlgebra laws) t * R.adj (atUnit (R.regAlgebra laws) t)) * Pr) := by
    intro t
    unfold PhaseComp.stateDensity
    rw [atU_ocomp, atU_ocomp, atU_ocut, atU_ocomp, atUnit_oadj]
  have hQd : ∀ c : R.OMap ((Rl.pieceWord x).map V.base) [],
      atUnit (R.regAlgebra laws) (C.costateDensity (Rl.pieceWord x) c) =
        Pr * (lc W C.comp * (R.adj (atUnit (R.regAlgebra laws) c) * atUnit (R.regAlgebra laws) c) * Pr) := by
    intro c
    unfold PhaseComp.costateDensity
    rw [atU_ocomp, atU_ocomp, atU_ocut, atU_ocomp, atUnit_oadj]
  have hPact : atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) (Rl.treeState x).1) =
      Pr * (lc W C.comp * (atUnit (R.regAlgebra laws) u' * R.adj (atUnit (R.regAlgebra laws) u')) * Pr) := by
    rw [Rl.act_treeState x hin]; exact hPd u'
  have hQact : atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) (Rl.capState x).1) =
      Pr * (lc W C.comp * (R.adj (atUnit (R.regAlgebra laws) c') * atUnit (R.regAlgebra laws) c') * Pr) := by
    rw [Rl.act_capState x hin]; exact hQd c'
  -- the block coordinates
  set γb := blockCoord laws hb g hcent with hγb
  have hw := twistedCoeff_eq laws hb g hcent
  -- the block components at the unit
  have hcbc : ∀ z, atUnit (R.regAlgebra laws) (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) Dst z) =
      lc W z * (atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) Dst.1) *
        (atUnit (R.regAlgebra laws) u' * (atUnit (R.regAlgebra laws) c' * Pr)) *
          atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) Dst.1)) := by
    intro z
    unfold PhaseComp.cornerBlockComponent
    rw [atU_ocut, atU_ocomp, atU_ocomp, atU_ocomp, atU_ocomp]
    simp only [Matrix.mul_assoc]
    rfl
  have hcbcL : ∀ z, R.IsCentral z →
      R.LeftLinear (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) Dst z) := by
    intro z hz
    unfold PhaseComp.cornerBlockComponent
    rw [← ocomp_ocut_right laws hz _ _ hbD.1 hbD.2.1]
    exact R.leftLinear_compNode laws hbD.1 _
  -- the product of the two densities cut by the corner
  have hcorner : atUnit (R.regAlgebra laws)
      (A.act (Rl.pieceWord x) (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).1) =
      lc W (∑ α, R.conj (γb α) • blockIdem α) *
        (atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) Dst.1) *
          (atUnit (R.regAlgebra laws) u' * (atUnit (R.regAlgebra laws) c' * Pr)) *
            atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) Dst.1)) := by
    unfold PhaseComp.cornerCut
    rw [hmul, hmul, hmul, atU_ocomp, atU_ocomp, atU_ocomp, hPact, hQact, ← hw]
    exact hdd.corner_densities_mul_sel laws (atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) Dst.1)) hAc hEP
  have hb_eq : A.act (Rl.pieceWord x) (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).1 =
      ∑ α, R.conj (γb α) • C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) Dst (blockIdem α) := by
    have hL1 : R.LeftLinear
        (A.act (Rl.pieceWord x) (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).1) :=
      (hbim _ (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).2).1
    have hL2 : R.LeftLinear (∑ α, R.conj (γb α) •
        C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) Dst (blockIdem α)) :=
      (leftLinearSub R _ _).sum_mem fun α _ => (leftLinearSub R _ _).smul_mem _ (hcbcL _ (hb.central α))
    have hat : atUnit (R.regAlgebra laws)
        (A.act (Rl.pieceWord x) (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).1) =
        atUnitLin laws _ (∑ α, R.conj (γb α) •
          C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) Dst (blockIdem α)) := by
      rw [map_sum, hcorner, lc_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, lc_smul, Matrix.smul_mul]
      change _ = R.conj (γb α) • atUnit (R.regAlgebra laws) _
      rw [hcbc]
    calc A.act (Rl.pieceWord x) (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).1
        = leftExtend (R.regAlgebra laws) (atUnit (R.regAlgebra laws)
            (A.act (Rl.pieceWord x) (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).1)) :=
          R.eq_leftExtend_atUnit laws hL1
      _ = leftExtend (R.regAlgebra laws) (atUnit (R.regAlgebra laws) (∑ α, R.conj (γb α) •
            C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) Dst (blockIdem α))) := congrArg _ hat
      _ = _ := (R.eq_leftExtend_atUnit laws hL2).symm
  have hnzP : γb ≠ 0 → C.stateDensity (Rl.pieceWord x) u' ≠ 0 := by
    intro hγ0 h0
    apply hγ0
    apply blockCoord_eq_zero laws hb g hcent
    apply hdd.densities_zero_tree laws
    rw [← hPd u', h0]
    ext p q
    simp [atUnit]
  have hnzQ : γb ≠ 0 → C.costateDensity (Rl.pieceWord x) c' ≠ 0 := by
    intro hγ0 h0
    apply hγ0
    apply blockCoord_eq_zero laws hb g hcent
    apply hdd.densities_zero_cup laws
    rw [← hQd c', h0]
    ext p q
    simp [atUnit]
  -- the realized fibre of the two states
  have hyP := Rl.treeState_mem x
  have hyQ := Rl.capState_mem x
  have hωP := Rl.omega'_treeState x
  have hωQ := Rl.omega'_capState x
  have hprod : ∀ s s', chkAt s s' (Rl.realization.omega' [] (Rl.pieceWord x)
      (wordProd (Rl.treeState x) (Rl.capState x)).1) =
      Rl.treeScale x * Rl.capScale x * Rl.treeSpinor x s * P.conj' (Rl.pairOverlap x) *
        P.conj' (Rl.capSpinor x s') := by
    intro s s'
    change opOfK (Rl.realization.omega' [] (Rl.pieceWord x) (wordProd (Rl.treeState x) (Rl.capState x)).1) s s' = _
    rw [hωmul _ _ hyP hyQ, Matrix.mul_apply]
    unfold Realizes.pairOverlap
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [opOfK]
    rw [hωP, hωQ, map_smul, map_smul, chkAt_gradedDensity, chkAt_gradedDensity, smul_eq_mul, smul_eq_mul,
      map_mul, hconj2]
    ring
  refine ⟨γb, reading_eq_blockCoord laws hb g hcent hread, hb_eq, ?_, ?_, fun h => ⟨hnzP h, hnzQ h⟩⟩
  · -- the zero case
    intro hov0
    have hω0 : Rl.realization.omega' [] (Rl.pieceWord x) (wordProd (Rl.treeState x) (Rl.capState x)).1 = 0 :=
      siteMatrix_eq_zero _ fun s s' => by rw [hprod, hov0, map_zero]; ring
    have hW0 : (wordProd (Rl.treeState x) (Rl.capState x)).1 = 0 :=
      Rl.realization.omega'_faithful _ (Rl.realization.wordProd_mem hyP hyQ) hω0
    have hact0 : ocomp laws (A.act (Rl.pieceWord x) (Rl.treeState x).1)
        (A.act (Rl.pieceWord x) (Rl.capState x).1) = 0 := by
      rw [← hmul, hW0]
      exact (A.act (Rl.pieceWord x)).map_zero
    have hm0 := congrArg (atUnit (R.regAlgebra laws)) hact0
    rw [atU_ocomp, hPact, hQact] at hm0
    apply blockCoord_eq_zero_of_cube laws hb g hcent
    apply hdd.densities_mul_zero laws
    rw [hm0]
    ext p q
    simp [atUnit]
  · -- the block multiples
    intro hγ0 hψx hψy hov z t hzt
    set N := atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) Dst.1) *
      (atUnit (R.regAlgebra laws) u' * (atUnit (R.regAlgebra laws) c' * Pr)) *
        atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) Dst.1) with hN
    set Zn := cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))
    have hZ'mem : (∑ j, z j • (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst)[j]) ∈
        C.actual [] (Rl.pieceWord x) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmemA _ (List.getElem_mem _))
    set Z'n : C.NMor [] (Rl.pieceWord x) :=
      ⟨∑ j, z j • (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst)[j], hZ'mem⟩
    have hactZ' : atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) Z'n.1) =
        lc W (∑ β, t β • blockIdem β) * N := by
      have h1 : A.act (Rl.pieceWord x) Z'n.1 = ∑ j, z j •
          A.act (Rl.pieceWord x) (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst)[j] := by
        change A.act (Rl.pieceWord x) (∑ j, z j • (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst)[j])
          = _
        rw [map_sum]
        simp only [map_smul]
      rw [h1, hzt]
      change atUnitLin laws _ _ = _
      rw [map_sum, lc_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_smul, lc_smul, Matrix.smul_mul]
      change t β • atUnit (R.regAlgebra laws) _ = _
      rw [hcbc]
    have htrace : ∀ (y : C.NMor [] (Rl.pieceWord x)) (τ : R.Reg → L.K),
        atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) y.1) = lc W τ * N →
        ∃ κ : L.K, ∀ α, Matrix.trace (R.adj (lc W (∑ β, R.conj (γb β) • blockIdem β) * N) *
          (lc W (blockIdem α) * (lc W τ * N))) = κ * Matrix.trace (lc Unit (blockIdem α)) := by
      intro y τ hy
      obtain ⟨κ, hall⟩ := exists_trace_pairing hA hb Zn y
      refine ⟨κ, fun α => ?_⟩
      rw [← hall α, ← htr (blockIdem α) (hb.central α) Zn.1 Zn.2 y.1 y.2, atU_ocomp, atUnit_oadj, atU_ocut,
        hcorner, hy]
    obtain ⟨κ', hκ'⟩ := htrace Z'n (∑ β, t β • blockIdem β) hactZ'
    obtain ⟨κZ, hκZ⟩ := htrace Zn (∑ β, R.conj (γb β) • blockIdem β) hcorner
    refine block_multiple laws hb N γb t κ' κZ hκ' hκZ ?_
    -- the cut product does not vanish
    intro h0
    have hZ0 : A.act (Rl.pieceWord x) Zn.1 = 0 := by
      rw [R.eq_leftExtend_atUnit laws (hbim _ Zn.2).1, hcorner, h0]
      ext p q
      simp [leftExtend]
    have hZ00 := hfaith Zn hZ0
    have hxy' := hxy
    change chkAt sx sy (Rl.realization.omega' [] (Rl.pieceWord x) Zn.1) = _ at hxy'
    rw [hZ00, map_zero, map_zero, hprod] at hxy'
    have hsP : Rl.treeScale x ≠ 0 := fun h => hnzP hγ0 (Rl.treeScale_zero x hin h)
    have hsQ : Rl.capScale x ≠ 0 := fun h => hnzQ hγ0 (Rl.capScale_zero x hin h)
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hsP hsQ) hψx) ?_) ?_ hxy'.symm
    · exact (map_ne_zero P.conj').mpr hov
    · exact (map_ne_zero P.conj').mpr hψy

/-! ## The tables of Step 4 at an input -/

/-- **The tables of Step 4 at an input of the realization are correct for `ζ_α(v^* u)`**
(Section 15), at the member: the corner tables in a chart over the record field, the checking entries of the cut
members at `(s_x, s_x)`, `(s_y, s_y)`, `(s_x, s_y)`, the two coordinates and the overlap, under the physical identities
at the input. The cut members are corner states of `D`; the cuts by `D` of the realized states are corner states in the
span of the cut members; `D` fixes the checking entries of the realized states at the three pairs of tuples; the
realization is multiplicative on the product of states; and the conjugation of `L′` extends that of the record field
and is an involution. -/
theorem stepFourTables_at (Rl : C.Realizes P E) (ms : CutMembersFn C)
    (hconj : ∀ c : L.K, P.conj' (P.ι (R.conj c)) = P.ι c) (hconj2 : ∀ c, P.conj' (P.conj' c) = c)
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) (x : ShapedInput R) (hin : Rl.inputs x)
    (sx sy : WordIdx V.spin (Rl.pieceWord x)) (Dst : C.NMor [] (Rl.pieceWord x))
    (tab : (List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K))
    (htab : CornerTablesAtL Rl.realization (Rl.pieceWord x) Dst (ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst)
      (cornerCut Dst (Rl.treeState x)).1 (cornerCut Dst (Rl.capState x)).1
      (fun α => C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) Dst (blockIdem α)) tab)
    (hphys : PhysicalPhaseAt Rl ms blockIdem x (Rl.inputs_dom x hin) sx sy Dst)
    (hx : Rl.treeSpinor x sx ≠ 0) (hy : Rl.capSpinor x sy ≠ 0)
    (hmem : ∀ m ∈ ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst, CornerState Rl.realization (Rl.pieceWord x) Dst m)
    (hcut : ∀ g : C.NMor [] (Rl.pieceWord x), g.1 ∈ Rl.realization.dom [] (Rl.pieceWord x) →
      CornerState Rl.realization (Rl.pieceWord x) Dst (cornerCut Dst g).1)
    (hspan : ∀ g : C.NMor [] (Rl.pieceWord x), g.1 ∈ Rl.realization.dom [] (Rl.pieceWord x) →
      (cornerCut Dst g).1 ∈ Submodule.span L.K
        (Set.range fun j : Fin (ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst).length =>
          (ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst)[j]))
    (hfix : ∀ g : C.NMor [] (Rl.pieceWord x), g.1 ∈ Rl.realization.dom [] (Rl.pieceWord x) →
      ∀ s ∈ [(sx, sx), (sy, sy), (sx, sy)],
        chkAt s.1 s.2 (Rl.realization.omega' [] (Rl.pieceWord x) (cornerCut Dst g).1) =
          chkAt s.1 s.2 (Rl.realization.omega' [] (Rl.pieceWord x) g.1))
    (hωmul : ∀ p q : C.NMor [] (Rl.pieceWord x), p.1 ∈ Rl.realization.dom [] (Rl.pieceWord x) →
      q.1 ∈ Rl.realization.dom [] (Rl.pieceWord x) →
        opOfK (Rl.realization.omega' [] (Rl.pieceWord x) (wordProd p q).1) =
          opOfK (Rl.realization.omega' [] (Rl.pieceWord x) p.1) *
            opOfK (Rl.realization.omega' [] (Rl.pieceWord x) q.1)) :
    StepFourTables P.L'.toValueCodecPresentation P.conj' a'
      (fun α => P.ι (∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ blockIdem α) i))
      (tab.1, (tab.2,
        (((ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst).map fun m =>
            chkAt sx sx (Rl.realization.omega' [] _ m),
          ((ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst).map fun m =>
              chkAt sy sy (Rl.realization.omega' [] _ m),
            (ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst).map fun m =>
              chkAt sx sy (Rl.realization.omega' [] _ m))),
          (Rl.treeSpinor x sx, (Rl.capSpinor x sy, Rl.pairOverlap x)))))
      (P.ι (∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i)) := by
  classical
  have hyP := Rl.treeState_mem x
  have hyQ := Rl.capState_mem x
  have hωP := Rl.omega'_treeState x
  have hωQ := Rl.omega'_capState x
  have hPQ' := Rl.realization.wordProd_mem hyP hyQ
  obtain ⟨γ, hζ, hPQ, h0, hblk, hnz⟩ := hphys
  obtain ⟨n, φ, Ψ, hread, hinj, rfl⟩ := htab
  let CC : CornerCoords P.ι (CornerState Rl.realization (Rl.pieceWord x) Dst)
      (Rl.realization.omega' [] (Rl.pieceWord x)) :=
    ⟨n, (ιVec P n).comp (φ.comp (A.act (Rl.pieceWord x))), Ψ, fun f hf => hread f hf⟩
  let Ms := fun α => C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) Dst (blockIdem α)
  let a := fun j : Fin (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst).length =>
    (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst)[j]
  have ha : ∀ j, CornerState Rl.realization (Rl.pieceWord x) Dst (a j) := fun j => hmem _ (List.getElem_mem _)
  have hμ : (fun β => P.ι (R.conj (γ β))) ≠ 0 → Rl.treeScale x ≠ 0 ∧ Rl.capScale x ≠ 0 := by
    intro hc
    have hγ : γ ≠ 0 := fun h => hc (funext fun β => by simp [h])
    obtain ⟨h1, h2⟩ := hnz hγ
    exact ⟨fun h => h1 (Rl.treeScale_zero x hin h), fun h => h2 (Rl.capScale_zero x hin h)⟩
  have hP : chkAt sx sx (Rl.realization.omega' [] (Rl.pieceWord x) (cornerCut Dst (Rl.treeState x)).1) =
      Rl.treeScale x * (Rl.treeSpinor x sx * P.conj' (Rl.treeSpinor x sx)) := by
    rw [hfix _ hyP (sx, sx) (by simp), hωP, map_smul, chkAt_gradedDensity, smul_eq_mul]
  have hQ : chkAt sy sy (Rl.realization.omega' [] (Rl.pieceWord x) (cornerCut Dst (Rl.capState x)).1) =
      Rl.capScale x * (Rl.capSpinor x sy * P.conj' (Rl.capSpinor x sy)) := by
    rw [hfix _ hyQ (sy, sy) (by simp), hωQ, map_smul, chkAt_gradedDensity, smul_eq_mul]
  have hZ : CC.Φ (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).1 =
      ∑ β, P.ι (R.conj (γ β)) • ιVec P n (φ (Ms β)) := by
    change ιVec P n (φ (A.act (Rl.pieceWord x) _)) = _
    rw [hPQ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, map_smulₛₗ]
  have hprod : chkAt sx sy (Rl.realization.omega' [] (Rl.pieceWord x)
      (wordProd (Rl.treeState x) (Rl.capState x)).1) =
      ∑ s, (Rl.treeScale x * (Rl.treeSpinor x sx * P.conj' (Rl.treeSpinor x s))) *
        (Rl.capScale x * (Rl.capSpinor x s * P.conj' (Rl.capSpinor x sy))) := by
    change opOfK (Rl.realization.omega' [] (Rl.pieceWord x) (wordProd (Rl.treeState x) (Rl.capState x)).1) sx sy = _
    rw [hωmul _ _ hyP hyQ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [opOfK]
    rw [hωP, hωQ, map_smul, map_smul, chkAt_gradedDensity, chkAt_gradedDensity, smul_eq_mul, smul_eq_mul]
  have hZxy : chkAt sx sy (Rl.realization.omega' [] (Rl.pieceWord x)
      (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).1) =
      Rl.treeScale x * Rl.capScale x * Rl.treeSpinor x sx * P.conj' (Rl.pairOverlap x) *
        P.conj' (Rl.capSpinor x sy) := by
    rw [hfix _ hPQ' (sx, sy) (by simp), hprod]
    unfold Realizes.pairOverlap
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hconj2]
    ring
  have hblock : (fun β => P.ι (R.conj (γ β))) ≠ 0 → Rl.pairOverlap x ≠ 0 →
      ∀ (z : Fin (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst).length → P.L'.K)
        (t : Fin (a' + 1) → P.L'.K), ∑ j, z j • CC.Φ (a j) = ∑ β, t β • ιVec P n (φ (Ms β)) →
          ∃ κ : P.L'.K, t = κ • fun β => P.ι (R.conj (γ β)) := by
    intro hc hov z t hzt
    have hγ : γ ≠ 0 := fun h => hc (funext fun β => by simp [h])
    have hK : ∀ (z : Fin (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst).length → L.K)
        (t : Fin (a' + 1) → L.K),
        ∑ j, z j • (fun e => φ (A.act (Rl.pieceWord x) (a j)) e) = ∑ β, t β • (fun e => φ (Ms β) e) →
        ∃ κ : L.K, t = κ • fun β => R.conj (γ β) := by
      intro z t h
      apply hblk hγ hx hy hov z t
      have hX : (∑ j, z j • A.act (Rl.pieceWord x) (a j) - ∑ β, t β • Ms β) ∈ Submodule.span L.K
          (Set.range (fun j : Fin (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst).length =>
            A.act (Rl.pieceWord x) (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst)[j]) ∪
              Set.range Ms) :=
        Submodule.sub_mem _
          (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨j, rfl⟩)))
          (Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨β, rfl⟩)))
      have h' := hinj _ hX (by
        rw [map_sub, map_sum, map_sum]
        simp only [map_smul]
        exact sub_eq_zero.mpr h)
      exact sub_eq_zero.mp h'
    exact Phase.blockMultiple_map P.ι (fun j e => φ (A.act (Rl.pieceWord x) (a j)) e)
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
    (cornerCut Dst (Rl.treeState x)).1 (cornerCut Dst (Rl.capState x)).1
    (cornerCut Dst (wordProd (Rl.treeState x) (Rl.capState x))).1 (hcut _ hPQ') (hspan _ hyP) (hspan _ hyQ)
    (hspan _ hPQ') (fun β => ιVec P n (φ (Ms β))) (fun β => P.ι (R.conj (γ β)))
    (fun α => P.ι (∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ blockIdem α) i))
    (Rl.treeSpinor x sx) (Rl.capSpinor x sy) (Rl.pairOverlap x) (Rl.treeScale x) (Rl.capScale x)
    (P.ι (∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i)) hx hy
    hμ hP hQ hZ hZxy hblock h0' he
  have hB : ∀ s s' : WordIdx V.spin (Rl.pieceWord x),
      List.ofFn (fun j : Fin (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst).length =>
        chkAt s s' (Rl.realization.omega' [] (Rl.pieceWord x) (a j))) =
      (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst).map fun m =>
        chkAt s s' (Rl.realization.omega' [] (Rl.pieceWord x) m) := fun s s' =>
    List.ofFn_getElem_eq_map (ms (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) Dst)
      (fun m => chkAt s s' (Rl.realization.omega' [] (Rl.pieceWord x) m))
  obtain ⟨J, E', A', M, P0, Q0, Bxx, Byy, Bxy, ψP', ψQ', ov', c', μP', μQ', htabs, rest⟩ := key
  refine ⟨J, E', A', M, P0, Q0, Bxx, Byy, Bxy, ψP', ψQ', ov', c', μP', μQ', ?_, rest⟩
  rw [← htabs]
  unfold Phase.Solve.tablesOf
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext (hB sx sx).symm (Prod.ext (hB sy sy).symm
    (hB sx sy).symm)) rfl))

/-! ## The program of Lemma 15.24 on the read inputs of one top label -/

/-- **A test of the live words on the tree inputs** at the member: a program of the tree input which is `false` at a
gated read shaped input exactly when its word of pieces is live at the member. -/
def LiveTestAt (Rl : C.Realizes P E) : Prop :=
  ∃ test : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) Bool
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) boolBitEncoding,
    ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → (test.run (E.raw x) = false ↔ C.LiveWord (Rl.pieceWord x))

/-- **The live words are tested on the tree inputs**: the word of sites of the pair of a gated read shaped input has
a site of spin dimension zero exactly when its word of pieces has a piece dead at the member, the spin dimensions of the
pieces being positive. -/
theorem liveTestAt (Rl : C.Realizes P E) (hspin : ∀ a, 0 < V.spin a) : LiveTestAt Rl := by
  let NodesE := listBitEncoding (finBitEncoding E.T.nodes)
  let BE := listBitEncoding (prodBitEncoding (finBitEncoding P.spinors.size) (listBitEncoding natBitEncoding))
  let WE := listBitEncoding (finBitEncoding P.sites.types)
  let PairE := SymPlGH.Evaluation.Odd.Overlap.rawProductPairBits P.sites P.spinors.size
  let pairP : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size)
      (SymPlGH.Evaluation.Odd.Overlap.RawProductPair P.sites P.spinors.size)
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) PairE :=
    (projectSecond NodesE PairE).comp (projectSecond NodesE (prodBitEncoding NodesE PairE))
  let wordP := (projectFirst WE (prodBitEncoding BE BE)).comp pairP
  let zeroP : Program (Fin P.sites.types) Bool (finBitEncoding P.sites.types) boolBitEncoding :=
    ofFiniteDomain _ _ fun t => decide (P.sites.spin t = 0)
  refine ⟨anyBoolFramedListProgram.comp ((mapFramedList zeroP).comp wordP), fun x _ _ hdx => ?_⟩
  have hpair : pairP.run (E.raw x) = P.overlapInput x := E.raw_pair x
  have hword : (P.overlapInput x).1 = (Rl.pieceWord x).map Rl.siteOf := Rl.pair_word x hdx
  change anyBoolFramedListProgram.run ((pairP.run (E.raw x)).1.map fun t => decide (P.sites.spin t = 0)) = false ↔ _
  rw [hpair, hword, List.map_map]
  constructor
  · intro h a ha
    by_contra hd
    have h1 : anyBoolFramedListProgram.run
        ((Rl.pieceWord x).map ((fun t => decide (P.sites.spin t = 0)) ∘ Rl.siteOf)) = true :=
      (anyBoolFramedListProgram_eq_true_iff _).2
        ⟨true, List.mem_map.2 ⟨a, ha, by simp [Rl.spin_dead a hd]⟩, rfl⟩
    rw [h] at h1
    exact Bool.false_ne_true h1
  · intro hl
    by_contra h
    have h' : anyBoolFramedListProgram.run
        ((Rl.pieceWord x).map ((fun t => decide (P.sites.spin t = 0)) ∘ Rl.siteOf)) = true := by
      simpa using h
    obtain ⟨v, hv, hv1⟩ := (anyBoolFramedListProgram_eq_true_iff _).1 h'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    simp only [Function.comp_apply, decide_eq_true_eq] at hv1
    rw [Rl.spin_eq a (hl a ha)] at hv1
    exact (hspin a).ne' hv1

/-- **A test of the readers on the tree inputs** at the member: a program of the tree input which is `false` at a gated
read shaped input exactly when the member does not cut the readers of its word of pieces to zero. -/
def ReaderTestAt (Rl : C.Realizes P E) : Prop :=
  ∃ test : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) Bool
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) boolBitEncoding,
    ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x →
      (test.run (E.raw x) = false ↔ ocut R C.comp (readerWord laws V.reader (Rl.pieceWord x)) ≠ 0)

/-- **The compressed density of a state vanishes where the member cuts the readers of the word to zero.** -/
theorem stateDensity_eq_zero_of_readers (C : PhaseComp A) (U : List (Fin V.pieces)) (t : R.OMap [] (U.map V.base))
    (h : ocut R C.comp (readerWord laws V.reader U) = 0) : C.stateDensity U t = 0 := by
  unfold PhaseComp.stateDensity pieceProj
  rw [h, ocomp_zero_left]

/-- **The entry of a gated input vanishes with the compressed density of its tree** at the member with
`ζ_α(α_g⁻¹ e) = 1` (Section 15): the block coordinates of `ζ_α(v^* u)` vanish when `P_U (e u u^*) P_U`
does. -/
theorem shapedReading_eq_zero_of_density (C : PhaseComp A) (x : ShapedInput R) (hx : x.gate)
    (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) {a' : ℕ} {blockIdem : Fin (a' + 1) → R.Reg → L.K}
    (hb : BlockIdems C.comp blockIdem)
    (hread : ∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ C.comp) i = 1)
    (hsel : ocomp laws (pieceProj laws V.reader C.comp U)
        (ocut R C.comp (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels))) =
      ocut R C.comp (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels)))
    (h0 : C.stateDensity U (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels)) = 0) :
    ∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i = 0 := by
  obtain ⟨hcent, hdd⟩ := densityData_of_gate C x hx U hU hb hsel
  have hPd : ∀ t : R.OMap [] (U.map V.base), atUnit (R.regAlgebra laws) (C.stateDensity U t) =
      atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) *
        (lc (WordIdx R.letterDim (U.map V.base)) C.comp *
          (atUnit (R.regAlgebra laws) t * R.adj (atUnit (R.regAlgebra laws) t)) *
            atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U)) := by
    intro t
    unfold PhaseComp.stateDensity
    rw [atU_ocomp, atU_ocomp, atU_ocut, atU_ocomp, atUnit_oadj]
  have hγ0 : blockCoord laws hb (R.topLabel x.tree x.treeLabels) hcent = 0 := by
    apply blockCoord_eq_zero laws hb _ hcent
    apply hdd.densities_zero_tree laws
    rw [← hPd, h0]
    ext p q
    simp [atUnit]
  rw [reading_eq_blockCoord laws hb _ hcent hread, hγ0]
  simp

/-- **Lemma 15.24 at the member on the read inputs of one top label, from the corner tables**: the program of
Lemma 15.24 exists on the tree inputs of the gated shaped inputs of the domain of the phase
data read at every position whose tree has the top label `g`, all of them inputs of the realization, the tree format
being correct on the read inputs of the domain, from the test of the actual trees, the tests of the
live words and of the readers, the vanishing of the entry at the inputs whose word of pieces is not live or has its
readers cut to zero, the compression with its tuples, the coordinates, overlap and checking entries programs, the facts
of the cut members and of the corner projections on live words (corner states, spanning, the checking entries fixed),
the realization multiplicative on the product of states on live words, and the physical identities of the linear
equations at every such input whose word of pieces is live with its readers not cut to zero, at every pair of checking
tuples.
The weights of the solve are the reading carried to the member,
`ζ_α(α_g⁻¹ 1_α)`. -/
theorem physPhaseProgram_of_cornerTables (Rl : C.Realizes P E) (ms : CutMembersFn C)
    (hcorrect : E.CorrectReadOn P.dom)
    (hconj : ∀ c : L.K, P.conj' (P.ι (R.conj c)) = P.ι c) (hconj2 : ∀ c, P.conj' (P.conj' c) = c)
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) (g : R.Perms)
    (hin : ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → R.topLabel x.tree x.treeLabels = g → Rl.inputs x)
    (htest : E.ActualTreesTest) (hlive : LiveTestAt Rl) (hreaders : ReaderTestAt Rl)
    (hdead : ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → R.topLabel x.tree x.treeLabels = g →
      ¬ C.LiveWord (Rl.pieceWord x) →
        ∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i = 0)
    (hdeadR : ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → R.topLabel x.tree x.treeLabels = g →
      ocut R C.comp (readerWord laws V.reader (Rl.pieceWord x)) = 0 →
        ∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i = 0)
    (hcorner : CornerTablesProgramL Rl ms blockIdem) (hcoord : ProductValuesProgramAt Rl)
    (hov : OverlapProgramAt Rl) (hchk : CheckEntriesProgram Rl ms)
    (hmemF : ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → V.Colour),
      (∀ i j, cls i = cls j → U.get i = U.get j) → C.LiveWord U →
      ∀ D : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls) →
        ∀ m ∈ ms U cls D, CornerState Rl.realization U D m)
    (hcutF : ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → V.Colour),
      (∀ i j, cls i = cls j → U.get i = U.get j) → C.LiveWord U →
      ∀ D : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls) →
        ∀ g : C.NMor [] U, g.1 ∈ Rl.realization.dom [] U → CornerState Rl.realization U D (cornerCut D g).1)
    (hspanF : ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → V.Colour),
      (∀ i, V.colourLetter (cls i) = U.get i) → C.LiveWord U →
      ∀ D : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls) →
        ∀ g : C.NMor [] U, g.1 ∈ Rl.realization.dom [] U →
          (cornerCut D g).1 ∈ Submodule.span L.K (Set.range fun j : Fin (ms U cls D).length => (ms U cls D)[j]))
    (hfixF : ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → V.Colour),
      (∀ i j, cls i = cls j → U.get i = U.get j) → C.LiveWord U → ∀ s s' : WordIdx V.spin U,
      (∀ i j, cls i = cls j → (V.wordFun U s i).val = (V.wordFun U s j).val) →
      (∀ i j, cls i = cls j → (V.wordFun U s' i).val = (V.wordFun U s' j).val) →
      ∀ D : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls) →
        ∀ g : C.NMor [] U, g.1 ∈ Rl.realization.dom [] U →
          chkAt s s' (Rl.realization.omega' [] U (cornerCut D g).1) = chkAt s s' (Rl.realization.omega' [] U g.1))
    (hωmulF : ∀ (U : List (Fin V.pieces)), C.LiveWord U → ∀ p q : C.NMor [] U, p.1 ∈ Rl.realization.dom [] U →
      q.1 ∈ Rl.realization.dom [] U →
        opOfK (Rl.realization.omega' [] U (wordProd p q).1) =
          opOfK (Rl.realization.omega' [] U p.1) * opOfK (Rl.realization.omega' [] U q.1))
    (hphys : ∀ x : ShapedInput R, x.gate → x.IsRead → R.topLabel x.tree x.treeLabels = g →
      C.LiveWord (Rl.pieceWord x) → ocut R C.comp (readerWord laws V.reader (Rl.pieceWord x)) ≠ 0 →
      ∀ (sx sy : WordIdx V.spin (Rl.pieceWord x)) (Dst : C.NMor [] (Rl.pieceWord x)),
      Dst.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) →
        ∀ hdx : P.dom x, PhysicalPhaseAt Rl ms blockIdem x hdx sx sy Dst) :
    Nonempty (PhysPhaseProgram (F := E.frame) E.T P.spinors P.conj' E.reading (E.AdmissibleReadAtOn P.dom g)) := by
  obtain ⟨tables, htables⟩ := exists_tablesProgram Rl ms blockIdem hcorner hcoord hov hchk
  obtain ⟨test, htest⟩ := htest
  obtain ⟨ltest, hltest⟩ := hlive
  obtain ⟨rtest, hrtest⟩ := hreaders
  refine ⟨Phase.physPhaseProgram_of_testedTables (F := E.frame) E.T P.spinors P.conj' E.reading
    (E.AdmissibleReadAtOn P.dom g) a' (fun α => P.ι (∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ blockIdem α) i))
    (orBoolProgram.comp (test.fanout (orBoolProgram.comp (ltest.fanout rtest)))) tables ?_ ?_⟩
  · rintro raw - ⟨x, hdx, hx, hr, htop, rfl⟩ ht
    have ht' : test.run (E.raw x) = true ∨ ltest.run (E.raw x) = true ∨ rtest.run (E.raw x) = true := by
      change (test.run (E.raw x) || (ltest.run (E.raw x) || rtest.run (E.raw x))) = true at ht
      simpa only [Bool.or_eq_true] using ht
    rcases ht' with ht' | ht' | ht'
    · exact (htest x hx hr).2 ht'
    · have hl : ¬ C.LiveWord (Rl.pieceWord x) := fun hl => by
        rw [(hltest x hx hr hdx).2 hl] at ht'
        exact Bool.false_ne_true ht'
      rw [physTreeCoefficient_eqOn hcorrect x hdx hx hr, hdead x hx hr hdx htop hl, map_zero]
    · have hΘ : ocut R C.comp (readerWord laws V.reader (Rl.pieceWord x)) = 0 := by
        by_contra hΘ
        rw [(hrtest x hx hr hdx).2 hΘ] at ht'
        exact Bool.false_ne_true ht'
      rw [physTreeCoefficient_eqOn hcorrect x hdx hx hr, hdeadR x hx hr hdx htop hΘ, map_zero]
  · rintro raw - ⟨x, hdx, hx, hr, rfl, rfl⟩ ht
    have ht' : test.run (E.raw x) = false ∧ ltest.run (E.raw x) = false ∧ rtest.run (E.raw x) = false := by
      change (test.run (E.raw x) || (ltest.run (E.raw x) || rtest.run (E.raw x))) = false at ht
      simpa only [Bool.or_eq_false_iff] using ht
    have hl := (hltest x hx hr hdx).1 ht'.2.1
    have hΘ := (hrtest x hx hr hdx).1 ht'.2.2
    obtain ⟨sx, sy, Dst, tab, hnx, hny, hD, htab, htr⟩ :=
      htables x hx hr (hin x hx hr hdx rfl) hl hΘ ((htest x hx hr).1 ht'.1)
    have hph := hphys x hx hr rfl hl hΘ sx sy Dst hD hdx
    rw [htr, physTreeCoefficient_eqOn hcorrect x hdx hx hr]
    by_cases hψ : Rl.treeSpinor x sx = 0 ∨ Rl.capSpinor x sy = 0
    · refine (Phase.phaseSolveProgram_run_of_psi_zero' P.conj' a' _ _ _ _ _ _ _ hψ).trans ?_
      have hov0 : Rl.pairOverlap x = 0 := by
        unfold Realizes.pairOverlap
        rcases hψ with h | h
        · have hall : ∀ s, Rl.treeSpinor x s = 0 := fun s => by
            by_contra hs
            exact hnx ⟨s, hs⟩ h
          simp [hall]
        · have hall : ∀ s, Rl.capSpinor x s = 0 := fun s => by
            by_contra hs
            exact hny ⟨s, hs⟩ h
          simp [hall]
      obtain ⟨γ, hζ, -, h0, -, -⟩ := hph
      rw [hζ, h0 hov0]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, map_zero]
      rfl
    · push Not at hψ
      have hcls : ∀ i j, V.colourOf (Rl.pieceWord x) sx sy i = V.colourOf (Rl.pieceWord x) sx sy j →
          (Rl.pieceWord x).get i = (Rl.pieceWord x).get j := fun i j h =>
        (V.colourOf_const (Rl.pieceWord x) sx sy i j h).1
      have hsx : ∀ i j, V.colourOf (Rl.pieceWord x) sx sy i = V.colourOf (Rl.pieceWord x) sx sy j →
          (V.wordFun (Rl.pieceWord x) sx i).val = (V.wordFun (Rl.pieceWord x) sx j).val := fun i j h =>
        (V.colourOf_const (Rl.pieceWord x) sx sy i j h).2.1
      have hsy : ∀ i j, V.colourOf (Rl.pieceWord x) sx sy i = V.colourOf (Rl.pieceWord x) sx sy j →
          (V.wordFun (Rl.pieceWord x) sy i).val = (V.wordFun (Rl.pieceWord x) sy j).val := fun i j h =>
        (V.colourOf_const (Rl.pieceWord x) sx sy i j h).2.2
      have hfix : ∀ g' : C.NMor [] (Rl.pieceWord x), g'.1 ∈ Rl.realization.dom [] (Rl.pieceWord x) →
          ∀ s ∈ [(sx, sx), (sy, sy), (sx, sy)],
            chkAt s.1 s.2 (Rl.realization.omega' [] (Rl.pieceWord x) (cornerCut Dst g').1) =
              chkAt s.1 s.2 (Rl.realization.omega' [] (Rl.pieceWord x) g'.1) := by
        intro g' hg' s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · exact hfixF _ _ hcls hl sx sx hsx hsx Dst hD g' hg'
        · exact hfixF _ _ hcls hl sy sy hsy hsy Dst hD g' hg'
        · exact hfixF _ _ hcls hl sx sy hsx hsy Dst hD g' hg'
      exact Phase.phaseSolveProgram_of_stepFour _ _ _ _
        (stepFourTables_at Rl ms hconj hconj2 blockIdem x (hin x hx hr hdx rfl) sx sy Dst tab htab hph hψ.1 hψ.2
          (hmemF _ _ hcls hl Dst hD) (hcutF _ _ hcls hl Dst hD)
          (hspanF _ _ (fun i => V.colourLetter_colourOf (Rl.pieceWord x) sx sy i) hl Dst hD) hfix (hωmulF _ hl))

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
