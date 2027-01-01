module

public import SymPlGH.Evaluation.Ordinary.Palette.LineExtraPinch
public import SymPlGH.Evaluation.Ordinary.ProbeOddLines

/-!
# The passage of the commutant wire through a group of colour and odd wires

The last sentence of the lemma on translations by a moment. On an ordinary sheet with unit
diagonal, scale one and finite type, and a reference odd residue `r₀` with a nonzero moment, let
`E` be the realisable projection `pinchChannel` onto the wire `vec(D')` of two colour wires, `D'`
the commutant of the grades (`probeComm`), and let the translations be the transports
`lineTransport ℓ` of the moment vectors of the line letters `ℓ`, which generate the group of
translations `lineProbeGroup`.

A group of colour wires and odd wires is a list of kinds (`WireKind`): a colour wire is one strand,
an odd wire and a reversed odd wire are two strands seen through the isometric chart `oddIso`,
respectively `oddDualIso`, of the reference residue (`kindChart`). The group is the word
`groupWord ks` with the isometric chart `groupChart ks`, the Kronecker product of the charts of its
wires, whose range projection is `Q = groupChart ks * (groupChart ks)ᴴ`.

* `groupPassage_intertwines`, `groupPassage_onto`: the passage `c` of two colour wires through the
  group satisfies `c (E ⊗ Q) = (Q ⊗ E) c`; as `c` is unitary, it maps `vec(D')` beside the group
  onto the group beside `vec(D')`.
* `chartPassBlock`: the entries of the passage through the group in its chart, as operators on
  matrices (`chartPassBlock_eq_passage` reads them off `(Jᴴ ⊗ 1) c (1 ⊗ J)`); they keep `D'`
  (`chartPassBlock_mem`).
* `lineTransport_passBlock_comm_word`, `lineTransport_chartPassBlock_comm`: every translation
  commutes on `D'` with the entries of the passage through every word of colour wires and through
  every group of colour and odd wires;
* `translationGroup_chartPassBlock_comm`: the same for every element of the group of translations.

The assembled statement is `groupPassage_maps_onto_and_commutes_translations`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter lineTransport lineProbeGroup lineProbeCharge
  lineProbeCharge_apply)
open scoped Matrix Kronecker

section Words

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}

/-- The passage of two colour wires through the empty word is the identity. -/
theorem passBlock_empty (v v₀ : cI D (codePK C) .empty) (Z : Matrix (Fin n) (Fin n) ℂ) :
    passBlock .empty v v₀ Z = Z := by
  ext i j
  change ∑ k : Fin n × Fin n, cpair D (codePK C) .empty (v, (i, j)) (k, v₀) * Z k.1 k.2 = Z i j
  have e : ∀ k : Fin n × Fin n, cpair D (codePK C) .empty (v, (i, j)) (k, v₀) = if (i, j) = k then 1 else 0 :=
    fun k => crossing_right_empty_apply (codeAlphabet D (codePK C)) (codeCross D (codePK C)) pair v (i, j) k v₀
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The entries of the passage of two colour wires through a word `V`, read through a chart
`J` of `V`: `Σ_(w, w₀) conj(J w κ) J w₀ κ₀ · passBlock V w w₀`. -/
def chartPassBlock {V : Word Unit} {κ : Type} [Fintype κ] (J : Matrix (cI D (codePK C) V) κ ℂ)
    (k k₀ : κ) (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ w, ∑ w₀, (star (J w k) * J w₀ k₀) • passBlock V w w₀ Z

/-- **The entries of the passage through a word in a chart**: the passage
`(Jᴴ ⊗ 1) c (1 ⊗ J)` of two colour wires through the chart `J` of a word `V` moves `vec Z ⊗ e_κ₀`
to `Σ_κ e_κ ⊗ vec (chartPassBlock J κ κ₀ Z)`. -/
theorem chartPassBlock_eq_passage {V : Word Unit} {κ : Type} [Fintype κ] [DecidableEq κ]
    (J : Matrix (cI D (codePK C) V) κ ℂ) (k k₀ : κ) (Z : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ∑ p : Fin n × Fin n, ((Jᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * cpairM D (codePK C) V *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ J)) (k, (i, j)) (p, k₀) * Z p.1 p.2 =
      chartPassBlock J k k₀ Z i j := by
  have entry : ∀ p : Fin n × Fin n,
      ((Jᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * cpairM D (codePK C) V *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ J)) (k, (i, j)) (p, k₀) =
      ∑ w, ∑ w₀, star (J w k) * J w₀ k₀ * cpair D (codePK C) V (w, (i, j)) (p, w₀) := by
    intro p
    have h1 : ∀ w₀, ((Jᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * cpairM D (codePK C) V)
        (k, (i, j)) (p, w₀) = ∑ w, star (J w k) * cpair D (codePK C) V (w, (i, j)) (p, w₀) := by
      intro w₀
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single (i, j)]
      · simp only [kroneckerMap_apply, conjTranspose_apply, one_apply_eq, mul_one, cpairM, of_apply]
      · intro b _ hb
        simp only [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb, ite_false, mul_zero, zero_mul]
      · simp
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
    · simp only [kroneckerMap_apply, one_apply_eq, one_mul, h1, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w₀ _ => by ring
    · intro b _ hb
      refine Finset.sum_eq_zero fun w₀ _ => ?_
      simp only [kroneckerMap_apply, Matrix.one_apply, hb, ite_false, zero_mul, mul_zero]
    · simp
  have rhs : chartPassBlock J k k₀ Z i j =
      ∑ w, ∑ w₀, ∑ p : Fin n × Fin n, star (J w k) * J w₀ k₀ * cpair D (codePK C) V (w, (i, j)) (p, w₀) *
        Z p.1 p.2 := by
    simp only [chartPassBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passBlock, of_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w₀ _ =>
      Finset.sum_congr rfl fun p _ => by ring
  rw [rhs]
  simp only [entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_comm

end Words

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M)

section Commutant

include scale in
/-- **The passage through every word keeps the commutant of the grades.** -/
theorem passBlock_mem_commutant (V : Word Unit)
    (v v₀ : cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) V)
    {Z : Matrix (Fin L.order) (Fin L.order) ℂ} (hZ : Z ∈ probeComm (liftAtoms L frt)) :
    passBlock V v v₀ Z ∈ probeComm (liftAtoms L frt) :=
  passBlock_mem_probe (pinch_natE L hdiag scale frt V) v v₀ hZ

include scale in
/-- **The entries of the passage through a word in a chart keep the commutant of the grades.** -/
theorem chartPassBlock_mem {V : Word Unit} {κ : Type} [Fintype κ]
    (J : Matrix (cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) V) κ ℂ) (k k₀ : κ)
    {Z : Matrix (Fin L.order) (Fin L.order) ℂ} (hZ : Z ∈ probeComm (liftAtoms L frt)) :
    chartPassBlock J k k₀ Z ∈ probeComm (liftAtoms L frt) :=
  Submodule.sum_mem _ fun w _ => Submodule.sum_mem _ fun w₀ _ =>
    Submodule.smul_mem _ _ (passBlock_mem_commutant L hdiag scale frt V w w₀ hZ)

end Commutant

section Translations

variable {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

/-- **Every translation commutes with the passage through every word of colour wires**, on the
commutant of the grades. -/
theorem lineTransport_passBlock_comm_word (ℓ : LineLetter N) :
    ∀ (V : Word Unit) (v v₀ : cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) V)
      {Z : Matrix (Fin L.order) (Fin L.order) ℂ}, Z ∈ probeComm (liftAtoms L frt) →
      lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ (passBlock V v v₀ Z) =
        passBlock V v v₀ (lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ Z)
  | .empty, v, v₀, Z, _ => by rw [passBlock_empty, passBlock_empty]
  | .letter (), v, v₀, Z, hZ =>
      Palette.lineTransport_passBlock_comm L hdiag scale frt hr₀ hrh₀ hW₀ ℓ hZ v v₀
  | .tensor V W, (v, w), (v₀, w₀), Z, hZ => by
      rw [passBlock_tensor, passBlock_tensor,
        lineTransport_passBlock_comm_word ℓ W w w₀ (passBlock_mem_commutant L hdiag scale frt V v v₀ hZ),
        lineTransport_passBlock_comm_word ℓ V v v₀ hZ]

/-- **Every translation commutes with the entries of the passage through a word in a chart**, on
the commutant of the grades. -/
theorem lineTransport_chartPassBlock_comm (ℓ : LineLetter N) {V : Word Unit} {κ : Type} [Fintype κ]
    (J : Matrix (cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) V) κ ℂ) (k k₀ : κ)
    {Z : Matrix (Fin L.order) (Fin L.order) ℂ} (hZ : Z ∈ probeComm (liftAtoms L frt)) :
    lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ (chartPassBlock J k k₀ Z) =
      chartPassBlock J k k₀ (lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ Z) := by
  simp only [chartPassBlock, map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w₀ _ => ?_
  rw [lineTransport_passBlock_comm_word L hdiag scale frt hr₀ hrh₀ hW₀ ℓ V w w₀ hZ]

/-- The entries of the passage through a word in a chart, as a linear map of the commutant of the
grades. -/
def chartPassBlockₗ {V : Word Unit} {κ : Type} [Fintype κ]
    (J : Matrix (cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) V) κ ℂ) (k k₀ : κ) :
    probeComm (liftAtoms L frt) →ₗ[ℂ] probeComm (liftAtoms L frt) where
  toFun Z := ⟨chartPassBlock J k k₀ Z, chartPassBlock_mem L hdiag scale frt J k k₀ Z.2⟩
  map_add' Z Z' := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add, chartPassBlock, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w₀ _ => ?_
    congr 1
    ext i j
    simp only [passBlock, of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c Z := by
    refine Subtype.ext ?_
    simp only [SetLike.val_smul, chartPassBlock, Finset.smul_sum, RingHom.id_apply, smul_comm c]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w₀ _ => ?_
    congr 1
    ext i j
    simp only [passBlock, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

/-- **Every element of the group of translations commutes with the entries of the passage through
a word in a chart**, on the commutant of the grades. -/
theorem translationGroup_chartPassBlock_comm {V : Word Unit} {κ : Type} [Fintype κ]
    (J : Matrix (cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) V) κ ℂ) (k k₀ : κ)
    {g : probeComm (liftAtoms L frt) ≃ₗ[ℂ] probeComm (liftAtoms L frt)}
    (hg : g ∈ lineProbeGroup L hdiag scale frt (N := N) hr₀ hrh₀ hW₀)
    (Z : probeComm (liftAtoms L frt)) :
    g (chartPassBlockₗ L hdiag scale frt J k k₀ Z) = chartPassBlockₗ L hdiag scale frt J k k₀ (g Z) := by
  set Φ := chartPassBlockₗ L hdiag scale frt J k k₀
  induction hg using Subgroup.closure_induction generalizing Z with
  | mem x hx =>
    obtain ⟨ℓ, rfl⟩ := hx
    exact Subtype.ext (lineTransport_chartPassBlock_comm L hdiag scale frt hr₀ hrh₀ hW₀ ℓ J k k₀ Z.2)
  | one => rfl
  | mul x y _ _ hx hy =>
    exact (congrArg x (hy Z)).trans (hx (y Z))
  | inv x _ hx =>
    have hxx : ∀ y, x (x⁻¹ y) = y := fun y => x.apply_symm_apply y
    exact x.injective (by rw [hxx, hx, hxx])

section Groups

/-- **The passage through a word commutes with every projection on the word that the projection
`E` passes**: `c (E ⊗ Q) = (Q ⊗ E) c`, when `E` is natural for the passage through the word. -/
theorem chartRange_intertwines {n : ℕ} {D : TriangleData n} {PK E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    {V : Word Unit} {Q : Matrix (cI D PK V) (cI D PK V) ℂ} (hQ : ProjPasses D PK E Q)
    (natE : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E V) :
    cpairM D PK V * (E ⊗ₖ Q) = (Q ⊗ₖ E) * cpairM D PK V := by
  have h1 := (projPasses_iff Q).mp hQ
  have h2 := (naturalLeft_iff (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E V).mp natE
  change cpairM D PK V * (E ⊗ₖ (1 : Matrix (cI D PK V) (cI D PK V) ℂ)) =
    ((1 : Matrix (cI D PK V) (cI D PK V) ℂ) ⊗ₖ E) * cpairM D PK V at h2
  calc cpairM D PK V * (E ⊗ₖ Q)
      = cpairM D PK V * (E ⊗ₖ (1 : Matrix (cI D PK V) (cI D PK V) ℂ)) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Q) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = (Q ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          (((1 : Matrix (cI D PK V) (cI D PK V) ℂ) ⊗ₖ E) * cpairM D PK V) := by rw [h1, h2]
    _ = (Q ⊗ₖ E) * cpairM D PK V := by
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The passage through a word maps the range of `E ⊗ Q` onto the range of `Q ⊗ E`** for
orthogonal projections `E` and `Q` with `c (E ⊗ Q) = (Q ⊗ E) c`, since `c` is unitary. -/
theorem chartRange_onto {n : ℕ} {D : TriangleData n} {PK E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    {V : Word Unit} {Q : Matrix (cI D PK V) (cI D PK V) ℂ} (hE : Eᴴ = E) (hQh : Qᴴ = Q)
    (h : cpairM D PK V * (E ⊗ₖ Q) = (Q ⊗ₖ E) * cpairM D PK V)
    (w : cI D PK V × (Fin n × Fin n) → ℂ) (hw : (Q ⊗ₖ E) *ᵥ w = w) :
    ∃ u : (Fin n × Fin n) × cI D PK V → ℂ, (E ⊗ₖ Q) *ᵥ u = u ∧ cpairM D PK V *ᵥ u = w := by
  have co : cpairM D PK V * (cpairM D PK V)ᴴ = 1 :=
    crossing_coisometry (codeAlphabet D PK) (codeCross D PK) (fun _ _ => fourCycle_unitary D) pair V
  have h' : (E ⊗ₖ Q) * (cpairM D PK V)ᴴ = (cpairM D PK V)ᴴ * (Q ⊗ₖ E) := by
    have := congrArg Matrix.conjTranspose h
    simp only [conjTranspose_mul, conjTranspose_kronecker, hE, hQh] at this
    exact this
  refine ⟨(cpairM D PK V)ᴴ *ᵥ w, ?_, ?_⟩
  · rw [mulVec_mulVec, h', ← mulVec_mulVec, hw]
  · rw [mulVec_mulVec, co, one_mulVec]

/-- The kinds of wires of a group: a colour wire, an odd wire and a reversed odd wire. -/
inductive WireKind
  | colour
  | odd
  | reversed

/-- The colour wires that carry a wire of a given kind: one for a colour wire, two for an odd or
a reversed odd wire. -/
def kindWord : WireKind → Word Unit
  | .colour => strand
  | .odd => pair
  | .reversed => pair

/-- The colour wires that carry a group of wires. -/
def groupWord : List WireKind → Word Unit
  | [] => .empty
  | k :: ks => .tensor (kindWord k) (groupWord ks)

/-- One colour wire for each wire of a group: the index of the chart of the group. -/
def colourWord : List WireKind → Word Unit
  | [] => .empty
  | _ :: ks => .tensor strand (colourWord ks)

/-- The chart of a wire of a given kind: the identity on a colour wire, the isometric chart
`oddIso` of the reference residue on an odd wire, and its conjugate `oddDualIso` on a reversed odd
wire. -/
def kindChart (k : WireKind) :
    Matrix (cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (kindWord k))
      (cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) strand) ℂ :=
  match k with
  | .colour => (1 : Matrix (Fin L.order) (Fin L.order) ℂ)
  | .odd => probeRefChart L hdiag r₀
  | .reversed => oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀)

/-- The chart of a group of wires: the Kronecker product of the charts of its wires. -/
def groupChart : (ks : List WireKind) →
    Matrix (cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks))
      (cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (colourWord ks)) ℂ
  | [] => (1 : Matrix Unit Unit ℂ)
  | k :: ks => kindChart L hdiag frt (r₀ := r₀) k ⊗ₖ groupChart ks

include hW₀ in
/-- The chart of a wire is an isometry. -/
theorem kindChart_isometry (k : WireKind) :
    (kindChart L hdiag frt (r₀ := r₀) k)ᴴ * kindChart L hdiag frt (r₀ := r₀) k = 1 := by
  cases k with
  | colour => exact (conjTranspose_one (α := ℂ) (n := Fin L.order)).symm ▸ Matrix.one_mul _
  | odd => exact oddIso_isometry _ (probeRefPhi_norm L hW₀)
  | reversed => exact oddDualIso_isometry _ (probeRefPhi_norm L hW₀)

include hW₀ in
/-- **The chart of a group of colour and odd wires is an isometry.** -/
theorem groupChart_isometry : ∀ ks : List WireKind,
    (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ * groupChart L hdiag frt (r₀ := r₀) ks = 1
  | [] => (by simp : (1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ) = 1)
  | k :: ks => by
    change (kindChart L hdiag frt (r₀ := r₀) k ⊗ₖ groupChart L hdiag frt (r₀ := r₀) ks)ᴴ *
      (kindChart L hdiag frt (r₀ := r₀) k ⊗ₖ groupChart L hdiag frt (r₀ := r₀) ks) = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, kindChart_isometry L hdiag frt hW₀ k,
      groupChart_isometry ks, one_kronecker_one]

include scale hr₀ hrh₀ hW₀ in
/-- The projection `E` passes the range of the chart of a wire. -/
theorem kindChart_rangePasses (k : WireKind) :
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (kindChart L hdiag frt (r₀ := r₀) k * (kindChart L hdiag frt (r₀ := r₀) k)ᴴ) := by
  cases k with
  | colour =>
    change ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := strand) (Y := strand)
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) * (1 : Matrix (Fin L.order) (Fin L.order) ℂ)ᴴ)
    rw [conjTranspose_one, Matrix.mul_one]
    exact projPasses_one strand
  | odd => exact range_pinchPasses L hdiag scale frt hr₀ hrh₀ hW₀
  | reversed =>
    have h := range_pinchPasses L hdiag scale frt hr₀ hrh₀ hW₀
    have hr := pinchPasses_pairRotate (fun hg => lift_natR L hdiag scale frt hg)
      (pinch_idem L frt) (pinch_natE L hdiag scale frt pair) h
    change ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := pair) (Y := pair)
      (oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀) *
        (oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀))ᴴ)
    rw [oddDualIso_range]
    exact hr

include scale hr₀ hrh₀ hW₀ in
/-- **The projection `E` passes the range of the chart of every group of colour and odd
wires.** -/
theorem groupChart_rangePasses : ∀ ks : List WireKind,
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)
  | [] => by
    change ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := .empty) (Y := .empty) ((1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ)
    rw [conjTranspose_one, Matrix.mul_one]
    exact projPasses_one .empty
  | k :: ks => by
    change ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := .tensor (kindWord k) (groupWord ks)) (Y := .tensor (kindWord k) (groupWord ks))
      ((kindChart L hdiag frt (r₀ := r₀) k ⊗ₖ groupChart L hdiag frt (r₀ := r₀) ks) *
        (kindChart L hdiag frt (r₀ := r₀) k ⊗ₖ groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
    exact (kindChart_rangePasses L hdiag scale frt hr₀ hrh₀ hW₀ k).kron
      (groupChart_rangePasses ks) (pinch_idem L frt) (pinch_natE L hdiag scale frt (kindWord k))

/-- **The passage of the commutant wire through a group of colour and odd wires** (the last
sentence of the lemma on translations by a moment). For every group `ks` of colour wires, odd wires
and reversed odd wires, with chart `J = groupChart ks` and range projection `Q = J Jᴴ`, the passage
`c` of two colour wires through the group satisfies `c (E ⊗ Q) = (Q ⊗ E) c` and maps the range of
`E ⊗ Q` (`vec(D')` beside the group) onto the range of `Q ⊗ E` (the group beside `vec(D')`); and
every element of the group of translations commutes on `D'` with every entry of the passage through
the group read in its chart. -/
theorem groupPassage_maps_onto_and_commutes_translations (ks : List WireKind) :
    cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *
        (pinchChannel (liftAtoms L frt) ⊗ₖ
          (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) =
      ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
          pinchChannel (liftAtoms L frt)) *
        cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) ∧
    (∀ w, ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
          pinchChannel (liftAtoms L frt)) *ᵥ w = w →
      ∃ u, (pinchChannel (liftAtoms L frt) ⊗ₖ
          (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) *ᵥ u = u ∧
        cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *ᵥ u = w) ∧
    ∀ g ∈ lineProbeGroup L hdiag scale frt (N := N) hr₀ hrh₀ hW₀, ∀ k k₀ Z,
      g (chartPassBlockₗ L hdiag scale frt (groupChart L hdiag frt (r₀ := r₀) ks) k k₀ Z) =
        chartPassBlockₗ L hdiag scale frt (groupChart L hdiag frt (r₀ := r₀) ks) k k₀ (g Z) := by
  have hI := chartRange_intertwines (groupChart_rangePasses L hdiag scale frt hr₀ hrh₀ hW₀ ks)
    (pinch_natE L hdiag scale frt (groupWord ks))
  refine ⟨hI, fun w hw => chartRange_onto (pinch_orth (liftAtoms L frt)).hermitian
    (by rw [conjTranspose_mul, conjTranspose_conjTranspose]) hI w hw, fun g hg k k₀ Z =>
      translationGroup_chartPassBlock_comm L hdiag scale frt hr₀ hrh₀ hW₀ _ k k₀ hg Z⟩

end Groups

end Translations

end SymPlGH.Paper.OddMoment
