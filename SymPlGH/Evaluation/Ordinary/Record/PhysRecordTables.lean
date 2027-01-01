module

public import SymPlGH.Evaluation.Ordinary.Record.PhysAlgebraic
public import SymPlGH.Evaluation.Ordinary.Record.OrdinaryLiftRoute
public import SymPlGH.Evaluation.Ordinary.Record.RolesZeroCaseOdd
public import SymPlGH.Evaluation.Ordinary.Record.LineOddStrand
public import SymPlGH.Evaluation.Ordinary.Record.ProbeZeroPhys
public import SymPlGH.Evaluation.Ordinary.Record.RolesPinchClosed
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerBlocks

/-!
# The physical record tables over the probe charge and their value identity

See Theorem 17.1, Section 3 and Lemma 17.9. Let `Lf` be an ordinary lift of the interaction in normal form (scale one,
unit diagonal) with finite raw type and an odd live residue `r₀` below its period, and let
`N` be the period of its phases (even). The compiled letters are read on words of the code alphabet
(`physWordOf`): their dimensions (`physDimC`) and the physical class vectors (`physSv`, `physLv`).
The collected words are the blocks of trivial total probe charge (`LineBlock` of the charge
`lineProbeChargeOf` in the group `Γ_E`, Lemma 17.9).

Over an exact field `L` with an embedding `ι` of the coefficient field compatible with the complex
embeddings, a conjugation `σ` and a section `f` of its complex embedding on the entries of the
presented role matrices, of the tags and of any further finite set of algebraic numbers
(`PhysRecordField`, which exists: `nonempty_physRecordField`), the record tables are the presented
tables (`physTables`, `physRoles`) with the given tags, the roles determine the coupons and
conversely (`physRoles_coupon_roleOf`, `physRoles_roleOf_coupon`), and the value identity holds
for every nonempty connected input (`physValueIdentityCode`): it is `ordinaryValueIdentity` at the
lift `ordEmbLift` of `Lf` read through `ι`, with the zero case `hzero_probeCharge_of_roles`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)

/-- **The record field** (Lemma 17.26): an exact field `L` with an embedding of the coefficient
field compatible with the complex embeddings, a section of its complex embedding on the finite set
`S`, and a conjugation. -/
structure PhysRecordField {q : ℕ} (P : Presentation q) (S : Finset ℂ) where
  /-- The record field. -/
  L : ExactFieldPresentation
  /-- The embedding of the coefficient field. -/
  ι : P.field.K →ₐ[ℚ] L.K
  /-- It is compatible with the complex embeddings. -/
  hι : ∀ x, L.complexEmbedding (ι x) = P.field.complexEmbedding x
  /-- A section of the complex embedding on `S`. -/
  f : ℂ → L.K
  /-- The section property. -/
  hf : ∀ z ∈ S, L.complexEmbedding (f z) = z
  /-- The conjugation. -/
  σ : L.K →+* L.K
  /-- It reads as complex conjugation. -/
  hσ : ∀ x, L.complexEmbedding (σ x) = star (L.complexEmbedding x)

/-- A record field exists over every finite set of algebraic numbers. -/
theorem nonempty_physRecordField {q : ℕ} (P : Presentation q) (S : Finset ℂ) (alg : ∀ z ∈ S, IsAlgebraic ℚ z) :
    Nonempty (PhysRecordField P S) := by
  obtain ⟨L, φ, f, conj, hφ, hf, hc⟩ := exists_recordField_covering P.field S alg
  exact ⟨⟨L, φ, hφ, f, hf, conj, hc⟩⟩

/-- **A reference residue** (Theorem 17.1): a nonzero odd moment gives an odd live residue below the
period. -/
theorem exists_refResidue {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : SymPlGH.Assembly.OrdinaryLift D)
    (hodd : ∃ a n, Odd n ∧ liftMoment Lf a n ≠ 0) :
    ∃ r₀, Odd r₀ ∧ r₀ < Lf.period ∧ ∃ a, liftMoment Lf a r₀ ≠ 0 := by
  obtain ⟨a, n, hn, ha⟩ := hodd
  have hpos := Lf.toPeriodicLift.period_pos
  obtain ⟨k, hk⟩ := lift_period_even Lf
  refine ⟨n % Lf.period, ?_, Nat.mod_lt n hpos, a, ?_⟩
  · rw [Nat.odd_iff, Nat.mod_mod_of_dvd n (by rw [hk]; exact ⟨k, by ring⟩ : 2 ∣ Lf.period)]
    exact Nat.odd_iff.mp hn
  · rw [liftMoment_mod Lf (lift_rowPhase_pow_period Lf)]
    exact ha

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- The commutative group `Γ_E` of the probe charges at the period of the lift. -/
abbrev physChargeComm : CommGroup (lineProbeGroup Lf hdiag scale frt (N := Lf.period) hr₀ hrh₀ hW₀) :=
  lineProbeCommGroup P Lf hdiag scale frt (N := Lf.period) hr₀ hrh₀ hW₀

/-- `Γ_E` is finite Lemma 17.8. -/
abbrev physChargeFintype : Fintype (lineProbeGroup Lf hdiag scale frt (N := Lf.period) hr₀ hrh₀ hW₀) :=
  @Fintype.ofFinite _ (lineProbeGroup_finite_lift Lf hdiag scale frt (N := Lf.period) hr₀ hrh₀ hW₀)

/-- The probe charges have decidable equality. -/
abbrev physChargeDecEq : DecidableEq (lineProbeGroup Lf hdiag scale frt (N := Lf.period) hr₀ hrh₀ hW₀) :=
  Classical.decEq _

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq

/-- **The probe charge of the line letters** at the period of the lift (Lemma 17.9:
the blocks are collected by `Γ_E`). -/
abbrev physCharge : LineLetter Lf.period → lineProbeGroup Lf hdiag scale frt (N := Lf.period) hr₀ hrh₀ hW₀ :=
  lineProbeChargeOf Lf hdiag scale frt hr₀ hrh₀ hW₀

/-- The blocks of the probe charge. -/
abbrev PhysBlock : Type := LineBlock (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- The blocks of the probe charge are finitely many. -/
abbrev physBlockFintype : Fintype (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :=
  @lineBlockFintype _ _ (physChargeComm Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physChargeFintype Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)

attribute [local instance] physBlockFintype

/-- The dimension of a compiled letter: the number of coordinates of its word of the code alphabet. -/
abbrev physDimC (a : CompiledLetter Lf.period) : ℕ :=
  Fintype.card (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
    (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a))

/-- The physical class vectors on the coordinates of the letters. -/
def physSv (a : CompiledLetter Lf.period) (C : Fin Lf.order) (i : Fin (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀ a)) : ℂ :=
  physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a C ((Fintype.equivFin _).symm i)

/-- The physical line vectors on the coordinates of the letters. -/
def physLv (a : CompiledLetter Lf.period) (i : Fin (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀ a)) : ℂ :=
  physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a ⟨0, Lf.order_pos⟩ ((Fintype.equivFin _).symm i)

/-- The edge matrix `a H` of the lift. -/
abbrev physU (C D : Fin Lf.order) : ℂ := Lf.scale * Lf.core C D

/-- The weights `W_C(ℓ.1)` of the lift. -/
abbrev physWt (ℓ : LineLetter Lf.period) (C : Fin Lf.order) : ℂ := liftMoment Lf C ℓ.1

/-- The entries of the presented role matrices in physical coordinates. -/
abbrev physEntries : Finset ℂ :=
  presEntries P.field (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physU Lf) (physWt Lf)

include scale in
/-- The entries of the physical record tables are algebraic numbers. -/
theorem physEntries_algebraic : ∀ z ∈ physEntries Lf hdiag scale frt hr₀ hrh₀ hW₀, IsAlgebraic ℚ z :=
  presEntries_algebraic _ _ _ _ _ _ _
    (fun a C i => physVec_mem_algNum Lf hdiag scale frt hr₀ hrh₀ hW₀ a C _)
    (fun a i => physVec_mem_algNum Lf hdiag scale frt hr₀ hrh₀ hW₀ a _ _)
    (fun C D => by
      show Lf.scale * Lf.core C D ∈ algNum
      (first | rw [scale, one_mul] | (rw [scale]; dsimp only; rw [one_mul])); exact liftCore_mem_algNum Lf C D)
    (fun ℓ C => liftMoment_mem_algNum Lf C _)

section Tags

/-- **The tags of the record tables** (Lemma 17.27), read in `ℂ`: on every letter a finite family of
matrices summing to the identity. -/
structure PhysTagsC where
  /-- The number of tags on every letter. -/
  readers : Fin (Fintype.card (CompiledLetter Lf.period)) → ℕ
  /-- The tags. -/
  tag : ∀ a, Fin (readers a) → Matrix (Fin (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀) a))
    (Fin (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀) a)) ℂ
  /-- The tags resolve the identity. -/
  complete : ∀ a, ∑ i, tag a i = 1

variable {Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)

open Classical in
/-- The entries of the tags. -/
def PhysTagsC.entries : Finset ℂ :=
  Finset.univ.biUnion fun a => Finset.univ.biUnion fun i => Finset.univ.biUnion fun x =>
    Finset.univ.image fun y => T.tag a i x y

/-- Every tag entry lies in the entry set. -/
theorem PhysTagsC.mem_entries (a i x y) : T.tag a i x y ∈ T.entries := by
  classical
  unfold PhysTagsC.entries
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨a, i, x, y, rfl⟩

/-- The finite set the record field covers: the entries of the role matrices, of the tags and the
further numbers `extra`. -/
abbrev physCover (extra : Finset ℂ) : Finset ℂ :=
  physEntries Lf hdiag scale frt hr₀ hrh₀ hW₀ ∪ T.entries ∪ extra

include scale in
/-- **The record field exists** when the tags and the further numbers are algebraic. -/
theorem nonempty_physRecordField_cover (extra : Finset ℂ) (htag : ∀ a i x y, IsAlgebraic ℚ (T.tag a i x y))
    (hextra : ∀ z ∈ extra, IsAlgebraic ℚ z) : Nonempty (PhysRecordField P (physCover T extra)) := by
  classical
  refine nonempty_physRecordField P _ fun z hz => ?_
  rcases Finset.mem_union.mp hz with hz | hz
  · rcases Finset.mem_union.mp hz with hz | hz
    · exact physEntries_algebraic Lf hdiag scale frt hr₀ hrh₀ hW₀ z hz
    · unfold PhysTagsC.entries at hz
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨a, i, x, y, rfl⟩ := hz
      exact htag a i x y
  · exact hextra z hz

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- One tag per letter, the identity. -/
def PhysTagsC.unit : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀ where
  readers _ := 1
  tag _ _ := 1
  complete _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]

/-- The entries of the unit tags are algebraic numbers. -/
theorem PhysTagsC.unit_algebraic (a i x y) : IsAlgebraic ℚ ((PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀).tag a i x y) := by
  simp only [PhysTagsC.unit, Matrix.one_apply]
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

variable {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The tags read in the record field. -/
abbrev physTag (a) (i : Fin (T.readers a)) :
    Matrix (Fin (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀) a))
      (Fin (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀) a)) R.L.K :=
  (T.tag a i).map R.f

/-- The tags of each letter of the physical record tables sum to the identity. -/
theorem physTag_complete (a) : ∑ i, physTag T R a i = 1 := by
  ext x y
  apply R.L.complexEmbedding.injective
  have h := congrFun (congrFun (T.complete a) x) y
  rw [Matrix.sum_apply] at h
  rw [Matrix.sum_apply, map_sum]
  simp only [physTag, Matrix.map_apply]
  rw [Finset.sum_congr rfl fun i _ => R.hf _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (T.mem_entries a i x y))), h]
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The role matrices read in the record field. -/
abbrev physMatIn :=
  presMatIn P.field R.L (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physU Lf) (physWt Lf) R.f

/-- **The physical record tables** (Lemma 17.27): the compiled letters on their code words, one
coupon per compiled role with its presented matrix in physical class coordinates, and the tags. -/
abbrev physTables : TypedRecordTables R.L :=
  presTables R.L (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (physMatIn T R) T.readers (physTag T R)
    (physTag_complete T R)

/-- **The roles of the physical record tables**, with the blocks of the probe charge. -/
abbrev physRoles : CompiledRoles (physTables T R) Lf.period
    (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :=
  presRoles R.L (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (physMatIn T R) T.readers (physTag T R)
    (physTag_complete T R)

/-- The role of a coupon of the physical record tables. -/
abbrev physRoleOf :
    Fin (physTables T R).signature.coupons →
      CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :=
  presRoleOf _ _ _ _ _ _ _

/-- **Every coupon is the coupon of a role.** -/
theorem physRoles_coupon_roleOf (c) :
    (physRoles T R).coupon
      (physRoleOf T R c) = c :=
  presRoles_coupon_roleOf _ _ _ _ _ _ _ c

/-- **The coupon determines the role.** -/
theorem physRoles_roleOf_coupon (k) :
    physRoleOf T R
      ((physRoles T R).coupon k) = k :=
  presRoles_roleOf_coupon _ _ _ _ _ _ _ k

/-- The class coordinates of the physical record tables. -/
abbrev physCoords :=
  presCoords R.L (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (physMatIn T R) T.readers (physTag T R)
    (physTag_complete T R)
    (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- The physical sort vectors are orthonormal. -/
theorem physSv_orth (a : CompiledLetter Lf.period) (C D : Fin Lf.order)
    (h : ∀ C D, ∑ z, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a C z) *
      physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a D z = if C = D then 1 else 0) :
    ∑ i, star (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀ a C i) * physSv Lf hdiag scale frt hr₀ hrh₀ hW₀ a D i =
      if C = D then 1 else 0 :=
  (Fintype.sum_equiv (Fintype.equivFin _).symm _ _ fun _ => rfl).trans (h C D)

/-- **The physical class coordinates are orthonormal.** -/
theorem physCoords_orthonormal : (physCoords T R).Orthonormal :=
  presCoords_orthonormal _ _ _ _ _ _ _ _ _
    (fun C D => physSv_orth .even C D (physVec_even_orth Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (fun o C D => physSv_orth (.odd o) C D (physVec_odd_orth Lf hdiag scale frt hr₀ hrh₀ hW₀ o))
    (fun r d => (Fintype.sum_equiv (Fintype.equivFin _).symm _ _ fun _ => rfl).trans
      (physVec_line_norm Lf hdiag scale frt hr₀ hrh₀ hW₀ r d ⟨0, Lf.order_pos⟩))

/-- The lift of the record reading. -/
abbrev physLift : SymPlGH.Assembly.OrdinaryLift fun x y => ordEmb P R.ι (P.interaction.table x y) :=
  ordEmbLift P R.ι R.hι Lf

/-- The single-vertex scalar `q / n` in the record field. -/
abbrev physSingleIn : R.L.K := (q : R.L.K) / (Lf.order : R.L.K)

/-- **The role matrices are the presented roles** (the hypothesis `hmat` of `ordinaryValueIdentity`). -/
theorem physTables_hmat (k) :
    roleValue (fun c => ((physTables T R).mat c).map R.L.complexEmbedding) k =
      presentedRole (physCoords T R)
        (liftU P (ordEmb P R.ι) R.L.complexEmbedding (physLift T R) 1)
        (liftWt (N := Lf.period) P (ordEmb P R.ι) R.L.complexEmbedding (physLift T R) fun _ => 1) k := by
  have hU : liftU P (ordEmb P R.ι) R.L.complexEmbedding (physLift T R) 1 = physU Lf := by
    funext C D
    simp only [liftU, map_one, div_one]
    rfl
  have hwt : liftWt (N := Lf.period) P (ordEmb P R.ι) R.L.complexEmbedding (physLift T R) (fun _ => 1) =
      physWt Lf := by
    funext ℓ C; simp [liftWt]; rfl
  refine Eq.trans ?_ (congrArg₂ (fun U wt => presentedRole (physCoords T R) U wt k) hU hwt).symm
  exact presTables_hmat P.field R.L _ _ _ _ _ _ R.f T.readers _ _
    (fun z hz => R.hf z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))) k

/-- **The value identity of the physical record tables over the probe charge** (Theorem 17.23 and Lemmas 17.9 and
17.8): for every nonempty connected input `ι(Z(G)) = c(G) · value(e(G))`, with the compiled scalar of the scale
`s = 1`, the line normalizations one and the single-vertex scalar `q / n`. -/
theorem physValueIdentityCode
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
      PlaneTreeCorrectOn (farOne G.val.val.val.edges)
        ((List.range G.val.val.val.vertices).map fun i => (false, i))
        G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G)) :
    ∀ G, R.ι (value P G.val.val) =
      compiledScalar Lf.toPeriodicLift.period_pos (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀))
          (1 : R.L.K) (physSingleIn T R) (fun _ => 1) (code G) *
        (physTables T R).value
          (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos
            (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)) (code G)) := by
  have hn : (Lf.order : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Lf.order_pos.ne'
  refine ordinaryValueIdentity (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) P R.ι
    (physRoles T R) Lf.toPeriodicLift.period_pos (fun _ => rfl) code hcode
    (physLift T R) (lift_rowPhase_pow_period Lf) 1 (physSingleIn T R) (fun _ => 1) (by simp) (fun _ => by simp)
    ?_ (physCoords T R)
    (physCoords_orthonormal T R)
    (physTables_hmat T R)
    (hzero_probeCharge_of_roles P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period) Lf.toPeriodicLift.period_pos
      (lift_period_even Lf) (lift_rowPhase_pow_period Lf) code hcode
      (rolesPass_pinch_lift P Lf hdiag scale frt hr₀ hrh₀ hW₀))
  simp only [physSingleIn, map_div₀, map_natCast]
  exact div_mul_cancel₀ _ hn

end Tags

end SymPlGH.Evaluation.Ordinary.TypedRecord
