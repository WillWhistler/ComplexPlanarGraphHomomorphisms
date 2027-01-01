module

public import SymPlGH.Evaluation.Odd.Chains.ChainActual
public import SymPlGH.Evaluation.Odd.Chains.MateNatural
public import SymPlGH.Evaluation.Odd.Chains.ProbePositions
public import SymPlGH.Evaluation.Odd.Chains.RightPassageUnitary
public import SymPlGH.Evaluation.Odd.Chains.ChainData

/-!
# The one-shore chains at a support pair (Lemma 15.16): assembly of `ChainData`

See Lemma 15.16. One shore of the support pair (`ShoreData`) is the cut wire
`M` with its endomorphism algebra, the probe `D` with its S-host, the seed of the corner, the right
action of the opened neutral algebra, and the chain squares over the common wire `WireData`.
From it the descended probe `P` (a special dagger Frobenius algebra, Lemma 15.16), the chain
`R : P W ⟶ W P` and its genuine mate `Rᵛ : P Wᵛ ⟶ Wᵛ P` are built, with all the properties
`ChainData` records (`ShoreData.probe`, `ShoreData.chainPassage`, `ShoreData.matePassage` and the
theorems below). The two shores with the shared wire and positions give `ChainCore`
(`SupportPairInputsCore.chainCore`, `exists_chainCore`), and `ChainData` when the positions of each shore
resolve the identity (`SupportPairInputs.chainData`, `exists_chainData`); the second shore is the mirror
(Lemma 15.16), the same construction with the shores exchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open EndAlgebra EndAlgebra.FrobeniusProbe

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **One shore of the support pair** (Lemma 15.16 for the left shore, (g) for the right one):
`own` are the positions of the own shore, `opp` those of the opposite shore. -/
structure ShoreData (act : ActualClass d) (Wi : WireData d) (dim : DimData d) {ho hp : ℕ}
    (own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)) (opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)) where
  /-- The cut wire `M` and `E = M Mᵛ` (Lemma 15.16). -/
  A : EndAlgebra d
  hl : A.Laws
  hs : A.Snake
  he : A.EvNorm
  /-- The probe with its S-host and the splitting of `Mᵛ ⊗_E (D M)` (Lemma 15.16). -/
  X : A.FrobeniusProbe hl hs
  /-- The seed of the corner (Lemma 15.16). -/
  G : X.SeedData
  /-- The right action of the opened neutral algebra (Lemma 15.16). -/
  Rd : X.RightActionData
  Dg : Rd.Dagger
  free : dim.dim (X.P ⊗ Rd.N.obj) = dim.dim (Rd.N.obj ⊗ X.P)
  /-- The chain squares over the common wire (Lemma 15.16). -/
  CS : ChainSquares G Rd Wi
  M_supp : unitLeft G.p A.M = 𝟙 A.M
  /-- The S-host fixes the curry of the right multiplication by each opposite position and by the
  corner `p` (in the proof of Lemma 15.16). -/
  p_fixed : ∃ s, FixesState X.c s ∧ A.stateAct s = unitRight G.p A.M
  opp_fixed : ∀ k, ∃ s, FixesState X.c s ∧ A.stateAct s = unitRight (opp k) A.M
  /-- The own positions commute with `N` and act centrally on the probe; `p` is full in `N`; the
  unit of `N` has a retraction (Lemma 15.16). -/
  own_N : ∀ i, UnitCommutes (own i) Rd.N.obj
  own_D : ∀ i, UnitCommutes (own i) X.DF.obj
  h' : ℂ
  full : h' • (d.adjoint Rd.N.mul ≫ (unitRight G.p Rd.N.obj ▷ Rd.N.obj) ≫ Rd.N.mul) = 𝟙 Rd.N.obj
  e : Rd.N.obj ⟶ 𝟙_ C
  split : Rd.N.unit ≫ e = 𝟙 (𝟙_ C)
  /-- The inputs are actual. -/
  c_actual : X.c.map ∈ act.actual
  ev_actual : A.ev ∈ act.actual
  ι_actual : X.ι ∈ act.actual
  Dmul_actual : X.DF.mul ∈ act.actual
  Dunit_actual : X.DF.unit ∈ act.actual
  v_actual : G.v ∈ act.actual
  r_actual : Rd.r ∈ act.actual
  φ_actual : Rd.φ ∈ act.actual
  Nunit_actual : Rd.N.unit ∈ act.actual
  W_actual : CS.ι ∈ act.actual

namespace ShoreData

variable {act : ActualClass d} {Wi : WireData d} {dim : DimData d} {ho hp : ℕ}
  {own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}
  (S : ShoreData act Wi dim own opp)

/-- **The descended probe** `P` (Lemma 15.16). -/
abbrev probe : FrobeniusAlgebra d := S.X.toFrobeniusP' S.he

/-- The comparison `b` of the chain data is unitary. -/
theorem b_unitary : S.Rd.b ≫ d.adjoint S.Rd.b = 𝟙 _ ∧ d.adjoint S.Rd.b ≫ S.Rd.b = 𝟙 _ :=
  S.Rd.b_unitary S.he S.Dg dim S.free

/-- The gauge projection commutes with the descended probe object. -/
theorem p_commutes : UnitCommutes S.G.p S.X.P := by
  obtain ⟨s, hs, ha⟩ := S.p_fixed
  exact S.X.unitCommutes_of_fixed S.he S.G.p hs ha

/-- **The chain** `R : P W ⟶ W P` as a unitary passage (Lemma 15.16). -/
def chainPassage : Passage d S.probe.obj Wi.W where
  map := S.CS.chain
  unitary_left := (S.CS.chain_unitary S.p_commutes S.M_supp S.b_unitary).1
  unitary_right := (S.CS.chain_unitary S.p_commutes S.M_supp S.b_unitary).2

/-- **The genuine mate** `Rᵛ : P Wᵛ ⟶ Wᵛ P` as a unitary passage (Lemma 15.16). -/
def matePassage : Passage d S.probe.obj Wi.Wd where
  map := wireMate (d := d) Wi.cup Wi.cap S.CS.chain
  unitary_left := S.CS.mate_unitary.1
  unitary_right := S.CS.mate_unitary.2

/-- The chain passage is natural for the multiplication of the probe. -/
theorem chain_mul : S.chainPassage.MulNatural S.probe :=
  S.CS.chain_mul S.he S.p_commutes S.b_unitary

/-- The chain passage respects the unit of the probe. -/
theorem chain_unit : S.chainPassage.UnitFlip S.probe :=
  S.CS.chain_unit S.he

/-- The mate passage is natural for the multiplication of the probe. -/
theorem mate_mul : S.matePassage.MulNatural S.probe :=
  wireMate_passMul (A := S.probe) Wi.cup Wi.cap Wi.snake_W Wi.snake_Wd
    (S.CS.chain_unitary S.p_commutes S.M_supp S.b_unitary) S.chain_mul

/-- The mate passage respects the unit of the probe. -/
theorem mate_unit : S.matePassage.UnitFlip S.probe :=
  wireMate_passUnit (A := S.probe) Wi.cup Wi.cap Wi.snake_Wd
    (S.CS.chain_unitary S.p_commutes S.M_supp S.b_unitary) S.chain_unit

/-- The chain passage is transparent to the seed of the wire. -/
theorem chain_seed : S.chainPassage.Transparent Wi.seed :=
  S.CS.chain_seed S.p_commutes S.b_unitary

/-- The cup passes from the chain passage to the mate passage. -/
theorem mate_cup : CupPasses Wi.cup S.chainPassage S.matePassage :=
  S.CS.chain_mate_cup S.p_commutes S.M_supp S.b_unitary

/-- The multiplication of the probe is actual. -/
theorem probe_mul_actual : S.probe.mul ∈ act.actual :=
  S.X.mulProgram_actual act S.c_actual S.ev_actual S.ι_actual S.Dmul_actual

/-- The unit of the probe is actual. -/
theorem probe_unit_actual : S.probe.unit ∈ act.actual :=
  S.X.unitP_actual act S.c_actual S.ev_actual S.ι_actual S.Dunit_actual

/-- The chain passage is actual (Lemma 15.16). -/
theorem chain_actual : S.chainPassage.map ∈ act.actual :=
  S.CS.chain_actual act S.c_actual S.ev_actual S.ι_actual S.v_actual S.r_actual S.φ_actual
    S.Nunit_actual S.W_actual

/-- The mate passage is actual when the cup and the cap are. -/
theorem mate_actual (hcup : Wi.cup ∈ act.actual) (hcap : Wi.cap ∈ act.actual) :
    S.matePassage.map ∈ act.actual :=
  S.CS.chainMate_actual act S.c_actual S.ev_actual S.ι_actual S.v_actual S.r_actual S.φ_actual
    S.Nunit_actual S.W_actual hcup hcap

/-- The opposite positions commute with the probe object. -/
theorem opp_commute (k : Fin hp) : UnitCommutes (opp k) S.probe.obj := by
  obtain ⟨s, hs, ha⟩ := S.opp_fixed k
  exact S.X.unitCommutes_of_fixed S.he (opp k) hs ha

/-- The own positions commute with the probe object. -/
theorem own_commute (i : Fin ho) : UnitCommutes (own i) S.probe.obj :=
  unitCommutes_left (G := S.G) (Rd := S.Rd) (own i) (S.own_N i) (S.own_D i) S.p_commutes
    S.b_unitary S.h' S.full S.e S.split

end ShoreData

variable (d) in
/-- **The inputs of Lemma 15.16 at a support pair, positions without the resolution of the identity**
(Lemma 15.16 at one specified pair of slots): the common wire with its seed, the positions of
both shores, a dimension function, the two shores (the left chain and its mirror, Lemma 15.16) and whole finite
type (Lemma 15.16). -/
structure SupportPairInputsCore (act : ActualClass d) where
  Wi : WireData d
  cup_actual : Wi.cup ∈ act.actual
  cap_actual : Wi.cap ∈ act.actual
  seed_actual : Wi.seed ∈ act.actual
  hL : ℕ
  hR : ℕ
  zL : Fin hL → (𝟙_ C ⟶ 𝟙_ C)
  zR : Fin hR → (𝟙_ C ⟶ 𝟙_ C)
  zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0
  zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0
  zL_actual : ∀ i, zL i ∈ act.actual
  zR_actual : ∀ j, zR j ∈ act.actual
  dim : DimData d
  left : ShoreData act Wi dim zL zR
  right : ShoreData act Wi dim zR zL
  finite : ActualFiniteRays act

variable (d) in
/-- **The inputs of Lemma 15.16 at a support pair**: the core with the positions of each shore resolving the
identity (Section 15). -/
structure SupportPairInputs (act : ActualClass d) extends SupportPairInputsCore d act where
  zL_sum : ∑ i, zL i = 𝟙 (𝟙_ C)
  zR_sum : ∑ j, zR j = 𝟙 (𝟙_ C)

namespace SupportPairInputsCore

variable {act : ActualClass d} (I : SupportPairInputsCore d act)

/-- **The one-shore chains at a support pair, positions without the resolution of the identity** (Lemma 15.16). -/
def chainCore : ChainCore d act where
  W := I.Wi.W
  Wd := I.Wi.Wd
  cup := I.Wi.cup
  cap := I.Wi.cap
  cup_actual := I.cup_actual
  cap_actual := I.cap_actual
  snake_W := I.Wi.snake_W
  snake_Wd := I.Wi.snake_Wd
  seed := I.Wi.seed
  seed_actual := I.seed_actual
  seed_iso := I.Wi.seed_iso
  hL := I.hL
  hR := I.hR
  zL := I.zL
  zR := I.zR
  zL_idem := I.zL_idem
  zR_idem := I.zR_idem
  zL_actual := I.zL_actual
  zR_actual := I.zR_actual
  P := I.left.probe
  Q := I.right.probe
  P_mul_actual := I.left.probe_mul_actual
  P_unit_actual := I.left.probe_unit_actual
  Q_mul_actual := I.right.probe_mul_actual
  Q_unit_actual := I.right.probe_unit_actual
  P_positions := ⟨I.left.own_commute, I.left.opp_commute⟩
  Q_positions := ⟨I.right.opp_commute, I.right.own_commute⟩
  R := I.left.chainPassage
  Rd := I.left.matePassage
  S := I.right.chainPassage
  Sd := I.right.matePassage
  R_actual := I.left.chain_actual
  Rd_actual := I.left.mate_actual I.cup_actual I.cap_actual
  S_actual := I.right.chain_actual
  Sd_actual := I.right.mate_actual I.cup_actual I.cap_actual
  R_mul := I.left.chain_mul
  R_unit := I.left.chain_unit
  Rd_mul := I.left.mate_mul
  Rd_unit := I.left.mate_unit
  S_mul := I.right.chain_mul
  S_unit := I.right.chain_unit
  Sd_mul := I.right.mate_mul
  Sd_unit := I.right.mate_unit
  R_seed := I.left.chain_seed
  S_seed := I.right.chain_seed
  R_mate := I.left.mate_cup
  S_mate := I.right.mate_cup
  finite := I.finite

end SupportPairInputsCore

/-- **The one-shore chains at a support pair** (Lemma 15.16). -/
def SupportPairInputs.chainData {act : ActualClass d} (I : SupportPairInputs d act) : ChainData d act where
  toChainCore := I.chainCore
  zL_sum := I.zL_sum
  zR_sum := I.zR_sum

end SymPlGH.Evaluation.Odd.Chains
