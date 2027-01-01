module

public import SymPlGH.Paper.Section17LayersQuadratic
public import SymPlGH.Evaluation.Ordinary.Record.PhysAlgebraic

/-!
# Lemma 17.22: the diagram of the normalised tensors

Lemma 17.22 is stated for the diagram whose edge tensors are `m^{-1/2} H` and whose moment vectors are the
moments divided by their norms, with the factor `c(G) = m^{|E|/2} ∏_{v ∈ V} ‖μ(deg v)‖`, equation (17.value).

On the code coordinates of the physical record tables (`physDimC`, `physSv`, `physLv`) the normalised tables
`normedTables` carry the presented role matrices of the edge matrix `normedU = H / √m` and of the weights
`normedWt ℓ = μ(ℓ) / ‖μ(ℓ)‖` (zero when the moment vector is zero). The record field covers their entries and
the numbers `√m` and `‖μ(d)‖` (`normedExtra`). The value identity `ι(Z(G)) = c(G) · val(e(G))` holds with the
compiled scalar at `s = √m` and the line normalisations `κ(ℓ) = ‖μ(ℓ)‖` (`normedValueIdentityCode`); a vanishing
moment vector gives the weight zero and the normalisation zero, so no normalisation needs to be invertible
(`physicalLink_of_lift_normed`). For an input with an edge whose lines are collected, the complex reading of
the compiled scalar is `m^{|E|/2} ∏_{v ∈ V} ‖μ(deg v)‖`, the degrees taken in the input graph
(`normedScalar_complex`), through the naming of the graph of the walk by the input graph
(`degree_walkIso`).

`diagram_normalised` is Lemma 17.22 in the printed form: the diagram in layers, the programs computing its
groups and the factor in polynomial time, the quadratic bound on the number of layers, the value identity
with `c(G)` as printed, and the vanishing when the lines cannot be collected (Lemma 17.9), where `c(G) = 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open SymPlGH.Evaluation.Parity
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)

/-! ## Degrees under the naming of the walk graph -/

/-- The degree of a vertex as a sum over the edges of the ends at it. -/
theorem multiGraph_degree_eq_sum {V E : Type} [Fintype E] [DecidableEq V] (G : MultiGraph V E) (v : V) :
    G.degree v = ∑ e, ((if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)) := by
  classical
  unfold MultiGraph.degree
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> congr 1

/-- **The degrees of the input graph are the degrees of the graph of the walk** under a naming. -/
theorem degree_walkIso {steps : List WalkStep} {hv : ValidWalk steps} {hl : LegsPaired steps} {g : GraphCode}
    {h : g.Valid} (I : WalkIso hv hl g h) (v : Fin (vertexCountN steps)) :
    (g.toGraph h).degree (I.vert v) = (walkGraph hv hl).degree v := by
  rw [multiGraph_degree_eq_sum, multiGraph_degree_eq_sum, ← Equiv.sum_comp I.edge]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases I.ends j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    simp only [I.vert.injective.eq_iff]
  · rw [← h1, ← h2]
    simp only [I.vert.injective.eq_iff]
    exact add_comm _ _

/-! ## The physical link without invertible normalisations -/

section Link

variable {N : ℕ} {q : ℕ} (P : Presentation q) {L : ExactFieldPresentation}
  (ι' : P.field.K →+* ℂ) (κ' : L.K →+* ℂ)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι' (P.interaction.table x y))

/-- **The physical link of an ordinary lift** for a nonzero `s` and line normalisations that vanish only where
the moment vector vanishes. -/
theorem physicalLink_of_lift_normed (s single : L.K) (κ : LineLetter N → L.K) (hs : κ' s ≠ 0)
    (hκ : ∀ ℓ : LineLetter N, κ' (κ ℓ) = 0 → ∀ C, liftMoment Lf C ℓ.1 = 0) (hper : ∀ x, Lf.rowPhase x ^ N = 1)
    (hsingle : κ' single * (Lf.order : ℂ) = (q : ℂ)) :
    PhysicalLink P ι' κ' (liftU P ι' κ' Lf s) (liftWt P ι' κ' Lf κ) s single κ Lf.rowClass
      Lf.rowPhase (fun C D => Lf.scale * Lf.core C D) where
  table x y := by rw [Lf.entry' x y]; ring
  period := hper
  edge C D := by unfold liftU; field_simp
  weight ℓ C := by
    have hsum : liftMoment Lf C ℓ.1 =
        ∑ x ∈ Finset.univ.filter (fun x => Lf.rowClass x = C), Lf.rowPhase x ^ (ℓ.1 : ℕ) := by
      unfold liftMoment
      rw [Finset.sum_filter]
    unfold liftWt
    rw [← hsum]
    by_cases h0 : κ' (κ ℓ) = 0
    · rw [h0, zero_mul, hκ ℓ h0 C]
    · exact mul_div_cancel₀ _ h0
  single := hsingle
  symm C D := by
    unfold liftU
    have := congrFun (congrFun Lf.core_symmetric C) D
    simp only [Matrix.transpose_apply] at this
    rw [this]

end Link

/-! ## The normalised tensors -/

section Normed

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **The norm `‖μ(d)‖`** of the vector of the moments at the degree `d`. -/
def momentNorm (d : ℕ) : ℝ := Real.sqrt (∑ C, Complex.normSq (liftMoment Lf C d))

theorem momentNorm_mod (d : ℕ) : momentNorm Lf (d % Lf.period) = momentNorm Lf d := by
  unfold momentNorm
  simp only [liftMoment_mod Lf (lift_rowPhase_pow_period Lf)]

/-- A moment vector of norm zero is zero. -/
theorem liftMoment_eq_zero_of_momentNorm {d : ℕ} (h : momentNorm Lf d = 0) (C : Fin Lf.order) :
    liftMoment Lf C d = 0 := by
  unfold momentNorm at h
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun C _ => Complex.normSq_nonneg _)] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun C _ => Complex.normSq_nonneg (liftMoment Lf C d)).mp h C
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp this

/-- **The edge tensor `m^{-1/2} H`.** -/
def normedU (C D : Fin Lf.order) : ℂ := Lf.scale * Lf.core C D / ((Real.sqrt Lf.order : ℝ) : ℂ)

/-- **The normalised moment vector** `μ(ℓ) / ‖μ(ℓ)‖` of a line letter (zero when the moment vector is zero). -/
def normedWt (ℓ : LineLetter Lf.period) (C : Fin Lf.order) : ℂ :=
  liftMoment Lf C ℓ.1 / ((momentNorm Lf ℓ.1 : ℝ) : ℂ)

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- The entries of the role matrices of the normalised tensors in physical coordinates. -/
abbrev normedEntries : Finset ℂ :=
  presEntries P.field (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (normedU Lf) (normedWt Lf)

open Classical in
/-- The numbers `√m` and `‖μ(d)‖`. -/
def normedScalars : Finset ℂ :=
  insert ((Real.sqrt Lf.order : ℝ) : ℂ)
    (Finset.univ.image fun ℓ : LineLetter Lf.period => ((momentNorm Lf ℓ.1 : ℝ) : ℂ))

open Classical in
/-- The further numbers the record field of the normalised tensors covers. -/
def normedExtra : Finset ℂ := normedEntries Lf hdiag scale frt hr₀ hrh₀ hW₀ ∪ normedScalars Lf

theorem sqrtOrder_mem_algNum : ((Real.sqrt Lf.order : ℝ) : ℂ) ∈ algNum :=
  sqrt_mem_algNum (Nat.cast_nonneg _) (by exact_mod_cast natCast_mem_algNum Lf.order)

theorem momentNorm_mem_algNum (d : ℕ) : ((momentNorm Lf d : ℝ) : ℂ) ∈ algNum :=
  sqrt_sum_normSq_mem_algNum _ fun C => liftMoment_mem_algNum Lf C d

include scale in
/-- **The further numbers are algebraic.** -/
theorem normedExtra_algebraic : ∀ z ∈ normedExtra Lf hdiag scale frt hr₀ hrh₀ hW₀, IsAlgebraic ℚ z := by
  classical
  intro z hz
  unfold normedExtra at hz
  rcases Finset.mem_union.mp hz with hz | hz
  · refine presEntries_algebraic _ _ _ _ _ _ _
      (fun a C i => physVec_mem_algNum Lf hdiag scale frt hr₀ hrh₀ hW₀ a C _)
      (fun a i => physVec_mem_algNum Lf hdiag scale frt hr₀ hrh₀ hW₀ a _ _)
      (fun C D => ?_) (fun ℓ C => ?_) z hz
    · show Lf.scale * Lf.core C D / ((Real.sqrt Lf.order : ℝ) : ℂ) ∈ algNum
      rw [scale, one_mul]
      exact div_mem (liftCore_mem_algNum Lf C D) (sqrtOrder_mem_algNum Lf)
    · exact div_mem (liftMoment_mem_algNum Lf C _) (momentNorm_mem_algNum Lf _)
  · rw [← mem_algNum]
    unfold normedScalars at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact sqrtOrder_mem_algNum Lf
    · obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.mp hz
      exact momentNorm_mem_algNum Lf _

variable {Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (R : PhysRecordField P (physCover T (normedExtra Lf hdiag scale frt hr₀ hrh₀ hW₀ ∪ extra)))

theorem normed_hf_extra {z : ℂ} (hz : z ∈ normedExtra Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    R.L.complexEmbedding (R.f z) = z :=
  R.hf z (Finset.mem_union_right _ (Finset.mem_union_left _ hz))

/-- **The record field of the normalised tensors exists** when the tags and the further numbers are
algebraic. -/
theorem nonempty_normedRecordField (extra : Finset ℂ) (htag : ∀ a i x y, IsAlgebraic ℚ (T.tag a i x y))
    (hextra : ∀ z ∈ extra, IsAlgebraic ℚ z) :
    Nonempty (PhysRecordField P (physCover T (normedExtra Lf hdiag scale frt hr₀ hrh₀ hW₀ ∪ extra))) := by
  classical
  refine nonempty_physRecordField_cover T _ htag fun z hz => ?_
  rcases Finset.mem_union.mp hz with hz | hz
  · exact normedExtra_algebraic Lf hdiag scale frt hr₀ hrh₀ hW₀ z hz
  · exact hextra z hz

/-- The scale `s = √m` in the record field. -/
abbrev normedS : R.L.K := R.f ((Real.sqrt Lf.order : ℝ) : ℂ)

/-- The line normalisations `κ(ℓ) = ‖μ(ℓ)‖` in the record field. -/
abbrev normedKappa (ℓ : LineLetter Lf.period) : R.L.K := R.f ((momentNorm Lf ℓ.1 : ℝ) : ℂ)

theorem normedS_complex : R.L.complexEmbedding (normedS T R) = ((Real.sqrt Lf.order : ℝ) : ℂ) := by
  classical
  refine normed_hf_extra T R ?_
  unfold normedExtra normedScalars
  exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

theorem normedKappa_complex (ℓ : LineLetter Lf.period) :
    R.L.complexEmbedding (normedKappa T R ℓ) = ((momentNorm Lf ℓ.1 : ℝ) : ℂ) := by
  classical
  refine normed_hf_extra T R ?_
  unfold normedExtra normedScalars
  exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, rfl⟩))

/-- The role matrices of the normalised tensors read in the record field. -/
abbrev normedMatIn :=
  presMatIn P.field R.L (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀) (normedU Lf) (normedWt Lf) R.f

/-- **The record tables of the normalised tensors**: the compiled letters on their code words, one coupon per
compiled role with its presented matrix for the edge `m^{-1/2} H` and the normalised moment vectors, and the
tags. -/
abbrev normedTables : TypedRecordTables R.L :=
  presTables R.L (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (normedMatIn T R) T.readers (physTag T R) (physTag_complete T R)

/-- The roles of the normalised tables, with the blocks of the probe charge. -/
abbrev normedRoles : CompiledRoles (normedTables T R) Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :=
  presRoles R.L (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (normedMatIn T R) T.readers (physTag T R) (physTag_complete T R)

/-- The class coordinates of the normalised tables. -/
abbrev normedCoords :=
  presCoords R.L (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (normedMatIn T R) T.readers (physTag T R) (physTag_complete T R)
    (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- The class coordinates of the normalised tables are orthonormal. -/
theorem normedCoords_orthonormal : (normedCoords T R).Orthonormal :=
  presCoords_orthonormal _ _ _ _ _ _ _ _ _
    (fun C D => physSv_orth .even C D (physVec_even_orth Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (fun o C D => physSv_orth (.odd o) C D (physVec_odd_orth Lf hdiag scale frt hr₀ hrh₀ hW₀ o))
    (fun r d => (Fintype.sum_equiv (Fintype.equivFin _).symm _ _ fun _ => rfl).trans
      (physVec_line_norm Lf hdiag scale frt hr₀ hrh₀ hW₀ r d ⟨0, Lf.order_pos⟩))

/-- **The role matrices of the normalised tables are the presented roles** of the lift at `s = √m` and
`κ(ℓ) = ‖μ(ℓ)‖`. -/
theorem normedTables_hmat (k) :
    roleValue (fun c => ((normedTables T R).mat c).map R.L.complexEmbedding) k =
      presentedRole (normedCoords T R)
        (liftU P (ordEmb P R.ι) R.L.complexEmbedding (physLift T R) (normedS T R))
        (liftWt (N := Lf.period) P (ordEmb P R.ι) R.L.complexEmbedding (physLift T R) (normedKappa T R)) k := by
  have hU : liftU P (ordEmb P R.ι) R.L.complexEmbedding (physLift T R) (normedS T R) = normedU Lf := by
    funext C D
    simp only [liftU]
    rw [normedS_complex T R]
    rfl
  have hwt : liftWt (N := Lf.period) P (ordEmb P R.ι) R.L.complexEmbedding (physLift T R) (normedKappa T R) =
      normedWt Lf := by
    funext ℓ C
    simp only [liftWt]
    rw [normedKappa_complex T R]
    rfl
  refine Eq.trans ?_ (congrArg₂ (fun U wt => presentedRole (normedCoords T R) U wt k) hU hwt).symm
  exact presTables_hmat P.field R.L _ _ _ _ _ _ R.f T.readers _ _
    (fun z hz => R.hf z (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hz)))) k

/-- **The value identity of the normalised tables** (equation (17.value)): for every nonempty connected input
`ι(Z(G)) = c(G) · val(e(G))`, with the compiled scalar at `s = √m`, the line normalisations `‖μ(ℓ)‖` and the
single-vertex scalar `q / m`. -/
theorem normedValueIdentityCode
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
      PlaneTreeCorrectOn (farOne G.val.val.val.edges)
        ((List.range G.val.val.val.vertices).map fun i => (false, i))
        G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G)) :
    ∀ G, R.ι (value P G.val.val) =
      compiledScalar Lf.toPeriodicLift.period_pos (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀))
          (normedS T R) (physSingleIn T R) (normedKappa T R) (code G) *
        (normedTables T R).value
          (compiledExprOf (normedRoles T R) Lf.toPeriodicLift.period_pos
            (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)) (code G)) := by
  intro G
  have hn : (Lf.order : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Lf.order_pos.ne'
  have hs : R.L.complexEmbedding (normedS T R) ≠ 0 := by
    rw [normedS_complex T R, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Lf.order_pos)).ne'
  have hκ : ∀ ℓ : LineLetter Lf.period, R.L.complexEmbedding (normedKappa T R ℓ) = 0 →
      ∀ C, liftMoment (physLift T R) C ℓ.1 = 0 := by
    intro ℓ h0 C
    rw [normedKappa_complex T R, Complex.ofReal_eq_zero] at h0
    exact liftMoment_eq_zero_of_momentNorm Lf h0 C
  have hsingle : R.L.complexEmbedding (physSingleIn T R) * ((physLift T R).order : ℂ) = (q : ℂ) := by
    simp only [physSingleIn, map_div₀, map_natCast]
    exact div_mul_cancel₀ _ hn
  have hid := compiledValueIdentity_collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) P
    (normedRoles T R) (ordEmb P R.ι) R.L.complexEmbedding Lf.toPeriodicLift.period_pos (fun _ => rfl) code hcode
    (normedS T R) (physSingleIn T R) (normedKappa T R) (normedTables T R).dim
    (fun k => ((normedTables T R).mat k).map R.L.complexEmbedding) (physLift T R).order_pos (normedCoords T R)
    (roleLaws_of_presented _ _ (normedCoords_orthonormal T R) _ (normedTables_hmat T R))
    (physicalLink_of_lift_normed P (ordEmb P R.ι) R.L.complexEmbedding (physLift T R) _ _ _ hs hκ
      (lift_rowPhase_pow_period Lf) hsingle)
    (hzero_probeCharge_of_roles P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period) Lf.toPeriodicLift.period_pos
      (lift_period_even Lf) (lift_rowPhase_pow_period Lf) code hcode
      (rolesPass_pinch_lift P Lf hdiag scale frt hr₀ hrh₀ hW₀)) G
  apply R.L.complexEmbedding.injective
  rw [map_mul]
  refine hid.trans ?_
  rw [exprValue_map]
  rfl

/-- **The factor `c(G)`** of an input: the compiled scalar at `s = √m` and `κ(ℓ) = ‖μ(ℓ)‖` of its plane tree
code. -/
abbrev normedScalar (G : NonemptyConnectedPublicGraphInput) : R.L.K :=
  compiledScalar Lf.toPeriodicLift.period_pos (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (normedS T R) (physSingleIn T R) (normedKappa T R) (recordTreeCode mapContourProgram G)

/-- **The factor as printed**: for an input with an edge whose lines are collected into blocks of trivial
charge, the complex reading of `c(G)` is `m^{|E|/2} ∏_{v ∈ V} ‖μ(deg v)‖`. -/
theorem normedScalar_complex (G : NonemptyConnectedPublicGraphInput) (h : G.val.val.val.Valid)
    (hE : 0 < G.val.val.val.edges.length)
    (hcol : collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (consumedLines Lf.toPeriodicLift.period_pos (recordTreeCode mapContourProgram G).2.1) ≠ none) :
    R.L.complexEmbedding (normedScalar T R G) =
      (((Lf.order : ℝ) ^ ((G.val.val.val.edges.length : ℝ) / 2) *
        ∏ v, momentNorm Lf ((G.val.val.val.toGraph h).degree v) : ℝ) : ℂ) := by
  have hc := recordTreeCode_correct mapContourProgram G
  set code := recordTreeCode mapContourProgram G with hcode
  obtain ⟨I⟩ := walkIso_of_correct h hc
  obtain ⟨bs, hbs⟩ := Option.ne_none_iff_exists'.mp hcol
  have hne : code.2.1 ≠ [] := by
    intro hnil
    have h0 := Fintype.card_congr I.edge
    rw [Fintype.card_fin] at h0
    have : IsEmpty (OutPos code.2.1) := ⟨fun j => by have := j.1.isLt; simp [hnil] at this⟩
    rw [Fintype.card_eq_zero] at h0
    omega
  simp only [normedScalar, compiledScalar, ← hcode, hbs, hne, ↓reduceIte]
  rw [compiledEdgeCount_of_correct hc, map_mul, map_pow, map_list_prod, List.map_map, list_prod_range_map,
    Finset.prod_range, normedS_complex T R]
  have hv : ∀ v : Fin (vertexCountN code.2.1),
      (R.L.complexEmbedding ∘ fun v => normedKappa T R (vertexLine Lf.toPeriodicLift.period_pos code.2.1 v)) v =
        ((momentNorm Lf ((G.val.val.val.toGraph h).degree (I.vert v)) : ℝ) : ℂ) := by
    intro v
    simp only [Function.comp_apply]
    rw [normedKappa_complex T R, vertexLine_fst, momentNorm_mod, degree_walkIso I v,
      degree_walkGraph]
  rw [Finset.prod_congr rfl fun v _ => hv v,
    Equiv.prod_comp I.vert (fun w => ((momentNorm Lf ((G.val.val.val.toGraph h).degree w) : ℝ) : ℂ))]
  have hpow : Real.sqrt (Lf.order : ℝ) ^ G.val.val.val.edges.length =
      (Lf.order : ℝ) ^ ((G.val.val.val.edges.length : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  rw [Complex.ofReal_mul, ← hpow, Complex.ofReal_pow, Complex.ofReal_prod]

include R in
theorem normedCollect_perm (occ : List (LineLetter Lf.period)) (bs : List (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) occ = some bs) :
    (bs.flatMap (normedRoles T R).words).Perm occ :=
  collectBlocks_perm _ occ bs h

/-- **Lemma 17.22, the diagram, as printed.** On the record tables of the normalised tensors (the edge
`m^{-1/2} H`, the moment vectors `μ(d) / ‖μ(d)‖`), for every nonempty connected input `G` (a plane graph, drawn
by the contour program): the closed diagram `e(G)` is the root followed by the layers of the compiled groups
of the plane tree code; a polynomial-time program computes these groups, and another computes the factor
`c(G)`; the number of layers is at most `200 (|V| + |E|)²`; `ι(Z(G)) = c(G) · val(e(G))`; when `G` has an edge
and its lines are collected into blocks of trivial charge, `c(G) = m^{|E|/2} ∏_{v ∈ V} ‖μ(deg v)‖` and so
`Z(G) = m^{|E|/2} ∏_{v ∈ V} ‖μ(deg v)‖ · val(e(G))` in `ℂ`; and otherwise, when the lines cannot be collected,
`c(G) = 0` and `Z(G) = 0` (the vanishing of Lemma 17.9). -/
theorem diagram_normalised_core :
    (∀ G, compiledExprOf (normedRoles T R) Lf.toPeriodicLift.period_pos
        (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)) (recordTreeCode mapContourProgram G) =
      compiledExpr (normedRoles T R)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (normedRoles T R).words
          (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)) (recordTreeCode mapContourProgram G))) ∧
    (∀ G, (publicGroupsProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos Ribbon.physRoleCode).run G =
      (compiledGroupsOf Lf.toPeriodicLift.period_pos (normedRoles T R).words
        (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)) (recordTreeCode mapContourProgram G)).map
        (encodeGroup Ribbon.physRoleCode)) ∧
    SymPlGH.Complexity.PolytimeComputable nonemptyConnectedPublicGraphBits (listBitEncoding (groupCodeBits _))
      (publicGroupsProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos Ribbon.physRoleCode).run ∧
    (∀ G, (publicScalarProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos (normedS T R) (physSingleIn T R) (normedKappa T R)).run G =
          normedScalar T R G) ∧
    SymPlGH.Complexity.PolytimeComputable nonemptyConnectedPublicGraphBits
      R.L.toValueCodecPresentation.bitEncoding
      (publicScalarProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos (normedS T R) (physSingleIn T R) (normedKappa T R)).run ∧
    (∀ G : NonemptyConnectedPublicGraphInput,
      diagramLayers (normedRoles T R).words
          (compiledGroupsOf Lf.toPeriodicLift.period_pos (normedRoles T R).words
            (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)) (recordTreeCode mapContourProgram G)) ≤
        200 * (G.val.val.val.vertices + G.val.val.val.edges.length) ^ 2) ∧
    (∀ G, R.ι (value P G.val.val) = normedScalar T R G *
      (normedTables T R).value (compiledExprOf (normedRoles T R) Lf.toPeriodicLift.period_pos
        (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)) (recordTreeCode mapContourProgram G))) ∧
    (∀ (G : NonemptyConnectedPublicGraphInput) (h : G.val.val.val.Valid), 0 < G.val.val.val.edges.length →
      collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (consumedLines Lf.toPeriodicLift.period_pos (recordTreeCode mapContourProgram G).2.1) ≠ none →
      R.L.complexEmbedding (normedScalar T R G) =
          (((Lf.order : ℝ) ^ ((G.val.val.val.edges.length : ℝ) / 2) *
            ∏ v, momentNorm Lf ((G.val.val.val.toGraph h).degree v) : ℝ) : ℂ) ∧
        P.field.complexEmbedding (value P G.val.val) =
          (((Lf.order : ℝ) ^ ((G.val.val.val.edges.length : ℝ) / 2) *
            ∏ v, momentNorm Lf ((G.val.val.val.toGraph h).degree v) : ℝ) : ℂ) *
          R.L.complexEmbedding ((normedTables T R).value (compiledExprOf (normedRoles T R)
            Lf.toPeriodicLift.period_pos (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀))
            (recordTreeCode mapContourProgram G)))) ∧
    (∀ G, collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (consumedLines Lf.toPeriodicLift.period_pos (recordTreeCode mapContourProgram G).2.1) = none →
      normedScalar T R G = 0 ∧ value P G.val.val = 0) := by
  have hval := normedValueIdentityCode T R (recordTreeCode mapContourProgram)
    (recordTreeCode_correct mapContourProgram)
  refine ⟨fun G => rfl, fun G => ?_, ?_, fun G => ?_, ?_, fun G => ?_, hval, fun G h hE hcol => ?_,
    fun G hG => ?_⟩
  · exact publicGroupsProgram_run mapContourProgram _ _ _ _ (normedRoles T R) rfl G
  · exact (publicGroupsProgram mapContourProgram _ _ _ _).polytime
  · exact publicScalarProgram_run mapContourProgram _ _ _ _ _ _ G
  · exact (publicScalarProgram mapContourProgram _ _ _ _ _ _).polytime
  · exact diagramLayers_le _ (normedRoles T R).words
      (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀))
      (fun occ bs h => normedCollect_perm T R occ bs h)
      (fun occ bs h b hb => collectBlocks_ne _ occ bs h b hb) (recordTreeCode_correct mapContourProgram G)
  · have hcG := normedScalar_complex T R G h hE hcol
    refine ⟨hcG, ?_⟩
    rw [← R.hι, hval G, map_mul, hcG]
  · have h0 : normedScalar T R G = 0 := by
      simp only [normedScalar, compiledScalar, hG]
    refine ⟨h0, ?_⟩
    have h : R.ι (value P G.val.val) = 0 := by
      rw [hval G]
      simp only [compiledScalar, hG, zero_mul]
    exact (map_eq_zero_iff R.ι R.ι.injective).mp h

end Normed

end SymPlGH.Paper.Section17
