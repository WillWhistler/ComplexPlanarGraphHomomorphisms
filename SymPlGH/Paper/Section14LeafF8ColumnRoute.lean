module

public import SymPlGH.Paper.Section14LeafF8ColumnBridge
public import SymPlGH.Paper.Section14LeafF8WordPassageEmb
public import SymPlGH.Paper.Section14LeafF8PermitInterface
public import SymPlGH.Paper.Section14MonoFrameBasis
public import SymPlGH.Paper.Section14MonoFrameCopies

/-!
# The column criterion at the route, with a monomial crossing (Section 14)

When the fused crossing of the route is monomial on distinct points (`Mono`), the images of the regular tuples of the
full frame are an orthonormal basis of the regular range of the datum of the typed names of the route in which the
product is pointwise (`routePointBasis`), the slot action of a list and the twist of a lift move the basis by `moveTup`
and `copyTup`; so a coupon of the route has a nonzero column at the first matrix unit of a block whose unit is the image
`b_q` of a regular tuple exactly when the passage of its output word carries `b_(g·(t·q)) ⊗ e_v` to a vector with a
nonzero inner product with its matrix applied to the passage of its input word at `b_q ⊗ e_y`
(`columnNonzero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.NativeOwner
  SymPlGH.Decision.Even.Exist SymPlGH.Paper.MonoFrame SymPlGH.Paper.LeafF8.Column SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The regular tuples of the full frame of the route. -/
abbrev RegTup := {τ : Tup X // IsRegularTup (routeFamily X) (routeSort X) τ}

noncomputable instance : Fintype (RegTup X) := Fintype.ofFinite _

/-- The image of a regular tuple in the regular range of the route. -/
def rb (τ : RegTup X) : Fin (routeRank X) → ℂ := basisVec (routeFamily X) (routeSort X) (routeResolution X) τ.1

theorem embMat_route_mul :
    embMat (routeTDatum X).mul = (routeFamily X).compMul (routeSort X) (routeResolution X).ι := by
  rw [CodeFamily.compMul_eq_compMulOf]
  exact embMat_map _ fun i j => routeTD_rangeSection X _ _ (ComplexRecordData.mul_mem _ i j)

theorem embVec_route_unit :
    embVec (routeTDatum X).unit = (routeFamily X).compUnit (routeSort X) (routeResolution X).ι := by
  funext i
  exact routeTD_rangeSection X _ _ (ComplexRecordData.unit_mem _ i)

theorem embMat_route_slotAction (g : (routeTDatum X).Perms) :
    embMat ((routeTDatum X).slotAction g) = (routeResolution X).α g :=
  embMat_map _ fun i j => routeTD_rangeSection X _ _ (ComplexRecordData.slotAction_mem _ g i j)

theorem embMat_route_twist (t : Equiv.Perm (ClassVariant D DL DR C)) :
    embMat (routeTwist X (routeTyping X) t) =
      copyReorderComp (routeCodes X) (routeSort X) (hcount X) (routeResolution X) t :=
  embMat_map _ fun i j => rangeSection_spec _ (routeTwistMem X t i j)

variable {X}

theorem rb_orth (h : FusedMono (routeFamily X)) (σ τ : RegTup X) :
    star (rb X σ) ⬝ᵥ rb X τ = if σ = τ then 1 else 0 := by
  unfold rb basisVec
  rw [star_mulVec_dot, Matrix.conjTranspose_conjTranspose, ← basisVec,
    iota_basisVec (routeFamily X) (routeSort X) (routeResolution X) h τ.1 τ.2]
  by_cases e : σ = τ
  · subst e; simp [dotProduct, Pi.single_apply]
  · have : σ.1 ≠ τ.1 := fun h' => e (Subtype.ext h')
    simp [e, Pi.single_apply, Ne.symm this, dotProduct]

theorem rb_coef (v : Fin (routeRank X) → ℂ) (τ : RegTup X) :
    coef (rb X) τ v = ((routeResolution X).ι *ᵥ v) τ.1 := by
  unfold coef rb basisVec
  rw [star_mulVec_dot, Matrix.conjTranspose_conjTranspose]
  simp [dotProduct, Pi.single_apply]

theorem rb_span (h : FusedMono (routeFamily X)) (v : Fin (routeRank X) → ℂ) :
    v = ∑ τ, coef (rb X) τ v • rb X τ := by
  classical
  have hv : v = (routeResolution X).ιᴴ *ᵥ ((routeResolution X).ι *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, (routeResolution X).iso, Matrix.one_mulVec]
  have hsum : (routeResolution X).ι *ᵥ v = ∑ x, ((routeResolution X).ι *ᵥ v) x • Pi.single x 1 := by
    funext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, hsum]
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => IsRegularTup (routeFamily X) (routeSort X) x)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x => ¬ IsRegularTup (routeFamily X) (routeSort X) x),
      ((routeResolution X).ι *ᵥ v) x • ((routeResolution X).ιᴴ *ᵥ Pi.single x 1) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [← basisVec, basisVec_eq_zero (routeFamily X) (routeSort X) (routeResolution X) h x
      (Finset.mem_filter.mp hx).2, smul_zero]
  rw [hzero, add_zero, Finset.sum_subtype (Finset.univ.filter fun x => IsRegularTup (routeFamily X) (routeSort X) x)
    (p := fun x => IsRegularTup (routeFamily X) (routeSort X) x) (fun x => by simp)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [rb_coef]
  rfl

theorem rb_mul (h : FusedMono (routeFamily X)) (σ τ : RegTup X) :
    (routeFamily X).compMul (routeSort X) (routeResolution X).ι *ᵥ kv (rb X σ) (rb X τ) =
      if σ = τ then rb X σ else 0 := by
  have e := compMul_mulVec_tensor (routeFamily X) (routeSort X) h (routeResolution X).ι (rb X σ) (rb X τ)
  change (routeFamily X).compMul (routeSort X) (routeResolution X).ι *ᵥ (fun ab => rb X σ ab.1 * rb X τ ab.2) = _
  rw [e]
  unfold rb
  rw [iota_basisVec (routeFamily X) (routeSort X) (routeResolution X) h σ.1 σ.2,
    iota_basisVec (routeFamily X) (routeSort X) (routeResolution X) h τ.1 τ.2]
  by_cases hst : σ = τ
  · subst hst
    have : (fun z => (Pi.single σ.1 (1 : ℂ) : Tup X → ℂ) z * (Pi.single σ.1 (1 : ℂ) : Tup X → ℂ) z) =
        (Pi.single σ.1 (1 : ℂ) : Tup X → ℂ) := by
      funext z; by_cases hz : z = σ.1 <;> simp [Pi.single_apply, hz]
    rw [this, if_pos rfl]; rfl
  · have hne : σ.1 ≠ τ.1 := fun e => hst (Subtype.ext e)
    have : (fun z => (Pi.single σ.1 (1 : ℂ) : Tup X → ℂ) z * (Pi.single τ.1 (1 : ℂ) : Tup X → ℂ) z) = 0 := by
      funext z
      by_cases hz : z = σ.1
      · subst hz; simp [Pi.single_apply, hne]
      · simp [Pi.single_apply, hz]
    rw [this, Matrix.mulVec_zero, if_neg hst]

theorem rb_unit (h : FusedMono (routeFamily X)) :
    (routeFamily X).compUnit (routeSort X) (routeResolution X).ι = ∑ τ, rb X τ := by
  classical
  rw [monoCompUnit (routeFamily X) (routeSort X) (routeResolution X) h,
    Finset.sum_subtype (Finset.univ.filter fun x => IsRegularTup (routeFamily X) (routeSort X) x)
      (p := fun x => IsRegularTup (routeFamily X) (routeSort X) x) (fun x => by simp)]
  rfl

/-- **The images of the regular tuples are a basis of points of the regular range of the route.** -/
theorem routePointBasis (h : FusedMono (routeFamily X)) :
    PointBasis (embMat (routeTDatum X).mul) (embVec (routeTDatum X).unit) (rb X) where
  orth := rb_orth h
  span := rb_span h
  mul σ τ := by rw [embMat_route_mul]; exact rb_mul h σ τ
  unit := by rw [embVec_route_unit]; exact rb_unit h

/-- The move of a regular tuple by a list. -/
def actR (g : SlotPerm ((routeFamily X).slotCount (routeSort X))) (τ : RegTup X) : RegTup X :=
  ⟨moveTup (routeFamily X) (routeSort X) g τ.1, isRegularTup_moveTup (routeFamily X) (routeSort X) g τ.1 τ.2⟩

/-- The move of a regular tuple by the copies of a lift. -/
def twR (t : Equiv.Perm (ClassVariant D DL DR C)) (τ : RegTup X) : RegTup X :=
  ⟨copyTup (routeCodes X) (routeSort X) (hcount X) t τ.1,
    isRegularTup_copyTup (routeCodes X) (routeSort X) (hcount X) t τ.1 τ.2⟩

theorem actR_injective (g : SlotPerm ((routeFamily X).slotCount (routeSort X))) :
    Function.Injective (actR (X := X) g) := by
  intro τ τ' e
  have e1 := congrArg (fun τ'' : RegTup X => (routeFamily X).sectorEmb (routeSort X) τ''.1) e
  simp only [actR, sectorEmb_moveTup] at e1
  apply Subtype.ext
  apply (routeFamily X).sectorEmb_injective (routeSort X)
  funext i
  have := congrFun e1 ((slotPerm (routeSort X) g) i)
  simpa using this

theorem twR_injective (t : Equiv.Perm (ClassVariant D DL DR C)) : Function.Injective (twR (X := X) t) := by
  intro τ τ' e
  have e1 := congrArg (fun τ'' : RegTup X => (routeFamily X).sectorEmb (routeSort X) τ''.1) e
  simp only [twR] at e1
  have h1 := sectorEmb_copyTup (routeCodes X) (routeSort X) (hcount X) t τ.1
  have h2 := sectorEmb_copyTup (routeCodes X) (routeSort X) (hcount X) t τ'.1
  change (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).sectorEmb (routeSort X)
    (copyTup (routeCodes X) (routeSort X) (hcount X) t τ.1) =
    (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).sectorEmb (routeSort X)
    (copyTup (routeCodes X) (routeSort X) (hcount X) t τ'.1) at e1
  rw [h1, h2] at e1
  apply Subtype.ext
  apply (routeFamily X).sectorEmb_injective (routeSort X)
  funext i
  have := congrFun e1 ((copySlotPerm (routeSort X) (hcount X) t) i)
  simp only [Equiv.symm_apply_apply] at this
  exact (relabelPt (routeCodes X) t).injective this

theorem alpha_basis (h : FusedMono (routeFamily X)) (g : SlotPerm ((routeFamily X).slotCount (routeSort X)))
    (τ : RegTup X) : (routeResolution X).α g *ᵥ rb X τ = rb X (actR g τ) := by
  rw [rb, (routeResolution X).α_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    iota_basisVec (routeFamily X) (routeSort X) (routeResolution X) h τ.1 τ.2,
    slotExchange_mulVec_single (routeFamily X) h]
  rfl

theorem alpha_rb (h : FusedMono (routeFamily X)) (g : (routeTDatum X).Perms)
    (τ : RegTup X) : embMat ((routeTDatum X).slotAction g) *ᵥ rb X τ = (1 : ℂ) • rb X (actR g τ) := by
  rw [one_smul, embMat_route_slotAction X g]
  exact alpha_basis h g τ

theorem twist_rb (h : FusedMono (routeFamily X)) (t : Equiv.Perm (ClassVariant D DL DR C)) :
    ∃ ξ : RegTup X → ℂ, (∀ τ, star (ξ τ) * ξ τ = 1) ∧
      ∀ τ, embMat (routeTwist X (routeTyping X) t) *ᵥ rb X τ = ξ τ • rb X (twR t τ) := by
  have key : ∀ τ : RegTup X, ∃ ζ : ℂ, star ζ * ζ = 1 ∧
      embMat (routeTwist X (routeTyping X) t) *ᵥ rb X τ = ζ • rb X (twR t τ) := by
    intro τ
    obtain ⟨-, ζ, hζ, e⟩ := monoCopyReorder (routeCodes X) (routeSort X) (hcount X) (routeResolution X) h t τ.1 τ.2
    refine ⟨ζ, ?_, ?_⟩
    · rw [Complex.star_def, Complex.conj_mul', hζ]; simp
    · rw [embMat_route_twist]
      exact e
  choose ξ hξ1 hξ2 using key
  exact ⟨ξ, hξ1, hξ2⟩

variable (X) in
/-- The global carrier of a lifted letter of the route at a lift. -/
abbrev letterCarrier (l : Equiv.Perm (ClassVariant D DL DR C))
    (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) :=
  globalCarrier ((routeLabelledName X (routeTyping X) ((routeKeyData X (routeTyping X)).names[nameOf a])
    (List.getElem_mem _)).carrier (orientOf a)) l

variable (X) in
/-- **The blocks of a lifted letter of the route**: the cabled passage blocks of the points of the slots. -/
def letterW (l : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length))
    (s' s : RegTup X) : Matrix (Fin ((lifted X).dim a)) (Fin ((lifted X).dim a)) ℂ :=
  cableBlocks (fun i => (letterCarrier X l a).pass (routeSort X i)) s'.1 s.1

/-- **A compressed passage passes the basis by its cabled blocks.** -/
theorem compPass_basisPassage (h : FusedMono (routeFamily X)) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : (routeFamily X).Carrier Y) :
    BasisPassage (rb X) ((routeFamily X).compPass P (routeSort X) (routeResolution X).ι)
      (fun s' s => cableBlocks (fun i => P.pass (routeSort X i)) s'.1 s.1) := by
  intro s z
  have hev : ev (rb X s) z = fun rz => basisVec (routeFamily X) (routeSort X) (routeResolution X) s.1 rz.1 *
      (if rz.2 = z then 1 else 0) := rfl
  rw [hev, monoCompPass (routeFamily X) (routeSort X) (routeResolution X) h P s.1 s.2 z]
  classical
  funext yr
  simp only [Finset.sum_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => IsRegularTup (routeFamily X) (routeSort X) x)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x => ¬ IsRegularTup (routeFamily X) (routeSort X) x),
      basisVec (routeFamily X) (routeSort X) (routeResolution X) x yr.2 *
        cableBlocks (fun _ => (routeFamily X).fusedPass P) ((routeFamily X).sectorEmb
          (routeSort X) x) ((routeFamily X).sectorEmb (routeSort X) s.1) yr.1 z = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [basisVec_eq_zero (routeFamily X) (routeSort X) (routeResolution X) h x (Finset.mem_filter.mp hx).2]
    simp
  rw [hzero, add_zero, Finset.sum_subtype (Finset.univ.filter fun x => IsRegularTup (routeFamily X) (routeSort X) x)
    (p := fun x => IsRegularTup (routeFamily X) (routeSort X) x) (fun x => by simp)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [cableBlocks_sectorEmb, Matrix.mulVec_single_one, mul_comm]
  rfl

/-- **Every lifted letter of the route passes the basis by its blocks.** -/
theorem letter_basisPassage (h : FusedMono (routeFamily X)) (l : Equiv.Perm (ClassVariant D DL DR C))
    (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) :
    BasisPassage (rb X) (embMat (((lifted X).passage (routeTD_laws X (routeTyping X)) l a).c)) (letterW X l a) := by
  have hp : embMat (((lifted X).passage (routeTD_laws X (routeTyping X)) l a).c) =
      (routeFamily X).compPass (letterCarrier X l a) (routeSort X) (routeResolution X).ι :=
    embMat_routeLifted_passage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (routePerm X) (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_rangeSection X _) _ l a
  intro s z
  exact (congrArg (· *ᵥ ev (rb X s) z) hp).trans (compPass_basisPassage h (letterCarrier X l a) s z)

end SymPlGH.Paper.LeafF8.Permit
