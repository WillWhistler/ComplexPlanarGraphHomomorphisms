module

public import SymPlGH.Even.Direct.Seed.SeedFielded
public import SymPlGH.Problem.ComputedRotationCutLift

/-!
# The seed value of an input is a multiple of its fielded value

See Lemma 14.3 (the checkerboard form: `V(G) = ∑_σ ∏_v β^(m_v) f_v(σ_v) ∏_(E_-) K ∏_F τ_F(σ)`,
where the factor `<w_i, w_(i+1)>` of `τ_F` is `U_(xy)`). For the seed plan of an input:

* a colour per vertex of the seed is a colouring of the sites (`seedSiteIndex`), and the colour of a
  black dart is the colour of its site (`seed_colOf`);
* the host ribbons close along the faces with the shores alternating, and the two ends of an edge
  of `E_-` are read at the same site (`seed_nxShore`, `seed_edgeCol`), so `value_closed` applies
  (`seed_value_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'}

/-- The rotation of the rotation predecessor is the dart. -/
theorem SeedMap.rotation_rotPred (M : MapCode) (well : M.WellFormed) {d : ℕ} (hd : d < M.dartCount) :
    M.rotation ⟨rotPred M well d,rotPred_lt M well hd⟩ = ⟨d,hd⟩ :=
  Fin.ext (rot_rotPred M well ⟨d,hd⟩)

set_option maxHeartbeats 650000 in
/-- The site of a dart is unchanged by the rotation. -/
theorem host_rotation (x : Input D) (d : Fin (board D x).dartCount) :
    publicBlockFaceHost (seedGraph x) ((board D x).rotation d) = publicBlockFaceHost (seedGraph x) d :=
  let graph := (seedGraph x).toOrdinaryInput
  let valid := graph.val.toPlanarHomMixedCode_valid (Classical.choose graph.property)
  congrArg finSumFinEquiv.symm
    (SymPlGH.Medial.computedRotationDartHost_rotation graph.val.toPlanarHomMixedCode valid d)

/-- The face host of the rotation predecessor is the face host of the dart. -/
theorem host_rotPred (x : Input D) (well : (board D x).WellFormed) {d : ℕ} (hd : d < (board D x).dartCount) :
    publicBlockFaceHost (seedGraph x) ⟨rotPred (board D x) well d,rotPred_lt (board D x) well hd⟩ =
      publicBlockFaceHost (seedGraph x) ⟨d,hd⟩ := by
  rw [← host_rotation x ⟨rotPred (board D x) well d,rotPred_lt (board D x) well hd⟩,
    rotation_rotPred (board D x) well hd]

/-- The vertices of the seed plan, indexed by the sites. -/
def seedSiteIndex (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) :
    Fin (seedPlanOf x well nm state).verts.length ≃ PublicExteriorSite (seedGraph x) :=
  (finCongr (seedPlanOf_verts_length x well nm state)).trans (seedSiteEquiv x)

/-- The vertex at a site index is the seed vertex of the site. -/
theorem seedSiteIndex_vert (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (i : Fin (seedPlanOf x well nm state).verts.length) :
    (seedPlanOf x well nm state).verts[i] = seedVertexOf x state (seedSiteIndex x well nm state i) := by
  exact seedPlanOf_verts_get x well nm state i.val i.isLt

/-- **The colour of a black dart is the colour of its site.** -/
theorem seed_colOf (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ [])
    (σ : Fin (seedPlanOf x well nm state).verts.length → Fin T.q) {d : ℕ} (h : d < (board D x).dartCount)
    (black : computedCheckerboardBit (board D x) ⟨d,h⟩ = true) :
    (seedPlanOf x well nm state).colOf σ d =
      (σ ((seedSiteIndex x well nm state).symm (publicBlockFaceHost (seedGraph x) ⟨d,h⟩))).val := by
  set i := (seedSiteIndex x well nm state).symm (publicBlockFaceHost (seedGraph x) ⟨d,h⟩)
  have mem : d ∈ (seedPlanOf x well nm state).verts[i].darts := by
    rw [seedSiteIndex_vert x well nm state i,seedVertexOf_darts x state _ (live _),Equiv.apply_symm_apply]
    exact (mem_siteBlacks x _ d).mpr ⟨h,black,rfl⟩
  exact (seedPlanOf x well nm state).colOf_dart (seedPlanOf_darts_nodup x well nm state live) σ i d mem

/-- The face rotation is the rotation of the pair. -/
theorem SeedMap.faceRotation_eq (M : MapCode) (d : Fin M.dartCount) : M.faceRotation d = M.rotation (M.pairing d) := rfl

/-- The face successor of a dart is its face rotation. -/
theorem faceNext_eq (x : Input D) {d : ℕ} (h : d < (board D x).dartCount) :
    (⟨faceNext (board D x) d,faceNext_lt (board D x) h⟩ : Fin (board D x).dartCount) = (board D x).faceRotation ⟨d,h⟩ :=
  Fin.ext (by simp [faceNext,h])

/-- The table pair of a dart is its pairing. -/
theorem pairOf_eq (x : Input D) {d : ℕ} (h : d < (board D x).dartCount) :
    (⟨pairOf (board D x) d,pairOf_lt (board D x) h⟩ : Fin (board D x).dartCount) = (board D x).pairing ⟨d,h⟩ :=
  Fin.ext (by simp [pairOf,h])

/-- The face successor of a black dart is black. -/
theorem faceNext_black (x : Input D) {d : ℕ} (h : d < (board D x).dartCount)
    (black : computedCheckerboardBit (board D x) ⟨d,h⟩ = true) :
    computedCheckerboardBit (board D x) ⟨faceNext (board D x) d,faceNext_lt (board D x) h⟩ = true := by
  rw [faceNext_eq x h,black_face x,black]

/-- The face host of the face successor is the face host of the dart. -/
theorem host_faceNext (x : Input D) {d : ℕ} (h : d < (board D x).dartCount) :
    publicBlockFaceHost (seedGraph x) ⟨faceNext (board D x) d,faceNext_lt (board D x) h⟩ =
      publicBlockFaceHost (seedGraph x) ((board D x).pairing ⟨d,h⟩) := by
  rw [faceNext_eq x h,SeedMap.faceRotation_eq,host_rotation]

/-- **The shores alternate along the black faces.** -/
theorem seed_nxShore (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ []) :
    ∀ d ∈ (seedPlanOf x well nm state).allDarts,
      (seedPlanOf x well nm state).shOf (faceNext (board D x) d) = !(seedPlanOf x well nm state).shOf d := by
  intro d hd
  obtain ⟨h,black⟩ := (mem_allDarts_seed x well nm state live d).mp hd
  have fl := faceNext_lt (board D x) h
  rw [seedPlanOf_shOf x well nm state live ((mem_allDarts_seed x well nm state live _).mpr
      ⟨fl, faceNext_black x h black⟩),
    seedPlanOf_shOf x well nm state live hd,dartShore_of_lt x fl,dartShore_of_lt x h,host_faceNext x h,
    host_shore_pairing]

/-- **The two ends of an edge of `E_-` are read at the same site**: the second end of an edge and
the face successor of its first end. -/
theorem seed_edgeCol (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ []) :
    ∀ e ∈ (seedPlanOf x well nm state).edges, ∀ σ : Fin (seedPlanOf x well nm state).verts.length → Fin T.q,
      (seedPlanOf x well nm state).colOf σ e.2 = (seedPlanOf x well nm state).colOf σ (faceNext (board D x) e.1) := by
  intro e he σ
  rw [seedPlanOf_edges] at he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  obtain ⟨h,black,_⟩ := (mem_shoreBlacks x true b).mp hb
  rw [dartBlack_of_lt x h] at black
  obtain ⟨h2,black2,_⟩ := (mem_shoreBlacks x false _).mp (partner_mem x well hb)
  rw [dartBlack_of_lt x h2] at black2
  have p := pairOf_lt (board D x) h
  rw [seed_colOf x well nm state live σ h2 black2,
    seed_colOf x well nm state live σ (faceNext_lt (board D x) h) (faceNext_black x h black),
    host_rotPred x well p,host_faceNext x h,pairOf_eq x h]

/-- **The closed value of the seed of an input** (Lemma 14.13). -/
theorem seed_value_closed {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld}
    {field : Bool → ℕ → ℕ → Fld} {E : EntranceCoupons T ι block field} {ws : WordProgram} {word : ℕ → Word}
    (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ [])
    (good : (seedPlanOf x well nm state).Good T E nm word) (more : WordProgram) (hws : ws = E.fixedWords ++ more)
    (c0 : ℕ → List ℕ) :
    sumCol T.alphabet.dim word ((seedPlanOf x well nm state).ribbons nm)
        (nodeProd T ws word ((seedPlanOf x well nm state).nodes T E nm)) c0 =
      ∑ σ : Fin (seedPlanOf x well nm state).verts.length → Fin T.q,
        (∏ i, ι (E.vconst (seedPlanOf x well nm state).verts[i].shore (seedPlanOf x well nm state).verts[i].state) *
          ι (field (seedPlanOf x well nm state).verts[i].shore (seedPlanOf x well nm state).verts[i].state (σ i).val)) *
          ((seedPlanOf x well nm state).allDarts.map
            ((seedPlanOf x well nm state).dartValue T E σ (faceNext (board D x)))).prod :=
  SeedPlan.value_closed T good (faceNext (board D x)) (seedPlanOf_cycles x well nm state live)
    (seedPlanOf_pairing x well nm state live) more hws c0 (seed_nxShore x well nm state live)
    (seed_edgeCol x well nm state live)

/-- The left end of an edge of the input. -/
def edgeLeft (x : Input D) (e : Fin (seedGraph x).val.edges.length) : Fin (seedGraph x).val.leftVertices :=
  ⟨((seedGraph x).val.edges.get e).1,(Classical.choose (seedGraph x).property e).1⟩

/-- The right end of an edge of the input. -/
def edgeRight (x : Input D) (e : Fin (seedGraph x).val.edges.length) : Fin (seedGraph x).val.rightVertices :=
  ⟨((seedGraph x).val.edges.get e).2,(Classical.choose (seedGraph x).property e).2⟩

omit [StarRing K'] in
/-- **A product over the black darts of the seed is a product over the black darts of the map.** -/
theorem seed_prod_allDarts (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ []) (g : ℕ → K') :
    ((seedPlanOf x well nm state).allDarts.map g).prod = ∏ b : PublicBlackDart (seedGraph x), g b.val.val := by
  classical
  have nd : (seedPlanOf x well nm state).allDarts.Nodup := seedPlanOf_darts_nodup x well nm state live
  let f : PublicBlackDart (seedGraph x) ↪ ℕ := ⟨fun b => b.val.val,fun a b h => Subtype.ext (Fin.ext h)⟩
  have same : (seedPlanOf x well nm state).allDarts.toFinset = Finset.univ.map f := by
    ext d
    simp only [List.mem_toFinset,Finset.mem_map,Finset.mem_univ,true_and]
    rw [mem_allDarts_seed x well nm state live d]
    constructor
    · rintro ⟨h,black⟩
      exact ⟨⟨⟨d,h⟩,black⟩,rfl⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b.val.isLt,b.property⟩
  rw [← List.prod_toFinset g nd,same,Finset.prod_map]
  rfl

/-- **The dart value of a black dart** is the factor `q⁻¹` (first end on the shore L) or `e`
(first end on the shore R) times the block entry at the colours of the two ends of its edge. -/
theorem seed_dartValue {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld}
    {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field)
    (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ [])
    (σ : Fin (seedPlanOf x well nm state).verts.length → Fin T.q) (b : PublicBlackDart (seedGraph x)) :
    (seedPlanOf x well nm state).dartValue T E σ (faceNext (board D x)) b.val.val =
      (if b.val.val % 2 = 1 then (T.q : K')⁻¹ else ι E.econst) *
        ι (block (σ ((seedSiteIndex x well nm state).symm
            (Sum.inl (edgeLeft x (publicBlockFaceEdge (seedGraph x) b.val))))).val
          (σ ((seedSiteIndex x well nm state).symm (Sum.inr
              (edgeRight x (publicBlockFaceEdge (seedGraph x) b.val))))).val) := by
  have h := b.val.isLt
  have black : computedCheckerboardBit (board D x) ⟨b.val.val,h⟩ = true := b.property
  have mem : b.val.val ∈ (seedPlanOf x well nm state).allDarts :=
    (mem_allDarts_seed x well nm state live _).mpr ⟨h,black⟩
  have ends := publicBlockFaceHosts_endpoints (seedGraph x) b.val
  dsimp only at ends
  unfold SeedPlan.dartValue
  rw [seedPlanOf_shOf x well nm state live mem,dartShore_of_lt x h,seed_colOf x well nm state live σ h black,
    seed_colOf x well nm state live σ (faceNext_lt (board D x) h) (faceNext_black x h black),faceNext_eq x h]
  simp only [Fin.eta]
  by_cases odd : b.val.val % 2 = 1
  · rw [ite_eq_left odd] at ends
    obtain ⟨h1,h2⟩ := Prod.mk.inj ends
    rw [h1,h2,ite_eq_left odd]
    rfl
  · rw [ite_eq_right odd] at ends
    obtain ⟨h1,h2⟩ := Prod.mk.inj ends
    rw [h1,h2,ite_eq_right odd,map_mul]
    rfl

/-- The black darts of an input are its edges. -/
def seedBlackEquiv (x : Input D) : PublicBlackDart (seedGraph x) ≃ Fin (seedGraph x).val.edges.length :=
  publicBlackDartEquiv (seedGraph x) ((fieldedEvenCheckerboardSeedProgram D.residuePalette).run x.val.val).val.success

/-- The edge factor of the seed: `q⁻¹` on an edge of `E_+`, `e` on an edge of `E_-` (its black dart
first on the shore R). -/
def edgeScale {Fld : Type} [Field Fld] (ι : Fld →+* K') (econst : Fld) (x : Input D)
    (e : Fin (seedGraph x).val.edges.length) : K' :=
  if ((seedBlackEquiv x).symm e).val.val % 2 = 1 then (T.q : K')⁻¹ else ι econst

/-- **The value of the seed of an input over the sites** (Lemma 14.13): a sum over the colourings
`a` of the sites of the vertex constants and states and, edge by edge, of the edge factor times the
block entry at the colours of the two ends. -/
theorem seed_value_sites {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld}
    {field : Bool → ℕ → ℕ → Fld} {E : EntranceCoupons T ι block field} {ws : WordProgram} {word : ℕ → Word}
    (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ [])
    (good : (seedPlanOf x well nm state).Good T E nm word) (more : WordProgram) (hws : ws = E.fixedWords ++ more)
    (c0 : ℕ → List ℕ) :
    sumCol T.alphabet.dim word ((seedPlanOf x well nm state).ribbons nm)
        (nodeProd T ws word ((seedPlanOf x well nm state).nodes T E nm)) c0 =
      ∑ a : PublicExteriorSite (seedGraph x) → Fin T.q,
        (∏ v, ι (E.vconst (shoreSide v) (state v)) * ι (field (shoreSide v) (state v) (a v).val)) *
          ∏ e, edgeScale (T := T) ι E.econst x e *
            ι (block (a (Sum.inl (edgeLeft x e))).val (a (Sum.inr (edgeRight x e))).val) := by
  rw [seed_value_closed x well nm state live good more hws c0]
  refine Fintype.sum_equiv ((seedSiteIndex x well nm state).arrowCongr (Equiv.refl _)) _ _ fun σ => ?_
  congr 1
  · refine Fintype.prod_equiv (seedSiteIndex x well nm state) _ _ fun i => ?_
    rw [seedSiteIndex_vert x well nm state i]
    simp [seedVertexOf]
  · rw [seed_prod_allDarts x well nm state live]
    refine Fintype.prod_equiv (seedBlackEquiv x) _ _ fun b => ?_
    rw [seed_dartValue E x well nm state live σ b]
    simp only [edgeScale,Equiv.symm_apply_apply,Equiv.arrowCongr_apply,Equiv.coe_refl,Function.comp_apply,id]
    rfl

/-- The product of the field marks of a site at a colour. -/
def siteMarks (x : Input D) : PublicExteriorSite (seedGraph x) → Fin q → D.presentation.field.K :=
  Sum.elim (fun i c => ((x.val.val.val.val.leftMarks i).map fun l => D.presentation.leftFields.get l c).prod)
    (fun i c => ((x.val.val.val.val.rightMarks i).map fun l => D.presentation.rightFields.get l c).prod)

/-- The edge factor of the seed in the field of the datum. -/
def edgeScaleF (econst : D.presentation.field.K) (x : Input D) (e : Fin (seedGraph x).val.edges.length) :
    D.presentation.field.K :=
  if ((seedBlackEquiv x).symm e).val.val % 2 = 1 then (q : D.presentation.field.K)⁻¹ else econst

/-- The fielded value of an input as a sum over the colourings of its sites. -/
theorem fieldedValue_sites (x : Input D) :
    fieldedValue D.presentation x.val.val.val.val =
      ∑ a : PublicExteriorSite (seedGraph x) → Fin q,
        (∏ e, D.presentation.block (a (Sum.inl (edgeLeft x e))) (a (Sum.inr (edgeRight x e)))) *
          ∏ v, siteMarks x v (a v) := by
  classical
  rw [← (Equiv.sumArrowEquivProdArrow _ _ (Fin q)).symm.sum_comp,Fintype.sum_prod_type]
  unfold fieldedValue
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.prod_sum_type,mul_assoc]
  rfl

/-- **The seed value of an input is a nonzero multiple of its fielded value** (Lemma 14.13):
with the block of the table the block of the datum and the vertex state of every site its field
marks up to the scalar `λ_v`, the contraction of the seed is
`ι(∏_v c_v λ_v⁻¹ · ∏_e κ_e) · ι(fieldedValue)`, with `κ_e = q⁻¹` on `E_+` and `e` on `E_-`. -/
theorem seed_value_fielded {ι : D.presentation.field.K →+* K'} {block : ℕ → ℕ → D.presentation.field.K}
    {field : Bool → ℕ → ℕ → D.presentation.field.K} {E : EntranceCoupons T ι block field}
    {ws : WordProgram} {word : ℕ → Word}
    (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ [])
    (good : (seedPlanOf x well nm state).Good T E nm word) (more : WordProgram) (hws : ws = E.fixedWords ++ more)
    (c0 : ℕ → List ℕ) (hq : T.q = q)
    (hblock : ∀ a b (ha : a < q) (hb : b < q), block a b = D.presentation.block ⟨a,ha⟩ ⟨b,hb⟩)
    (lam : PublicExteriorSite (seedGraph x) → D.presentation.field.K) (hlam : ∀ v, lam v ≠ 0)
    (hstate : ∀ v (c : Fin q), siteMarks x v c = lam v * field (shoreSide v) (state v) c.val) :
    sumCol T.alphabet.dim word ((seedPlanOf x well nm state).ribbons nm)
        (nodeProd T ws word ((seedPlanOf x well nm state).nodes T E nm)) c0 =
      ι ((∏ v, E.vconst (shoreSide v) (state v) * (lam v)⁻¹) * ∏ e, edgeScaleF E.econst x e) *
        ι (fieldedValue D.presentation x.val.val.val.val) := by
  rw [seed_value_sites x well nm state live good more hws c0,fieldedValue_sites x,map_sum,Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr (finCongr hq)) _ _ fun a => ?_
  have hf : ∀ v, field (shoreSide v) (state v) (a v).val = (lam v)⁻¹ * siteMarks x v (finCongr hq (a v)) := by
    intro v
    rw [hstate,← mul_assoc,inv_mul_cancel₀ (hlam v),one_mul]
    rfl
  have hB : ∀ e, block (a (Sum.inl (edgeLeft x e))).val (a (Sum.inr (edgeRight x e))).val =
      D.presentation.block (finCongr hq (a (Sum.inl (edgeLeft x e)))) (finCongr hq (a (Sum.inr (edgeRight x e)))) :=
    fun e => hblock _ _ _ _
  have hS : ∀ e, edgeScale (T := T) ι E.econst x e = ι (edgeScaleF E.econst x e) := by
    intro e
    unfold edgeScale edgeScaleF
    split_ifs
    · rw [map_inv₀,map_natCast,hq]
    · rfl
  simp only [hf,hB,hS,Equiv.arrowCongr_apply,Equiv.coe_refl,Function.comp_apply,id,Equiv.refl_symm]
  simp only [← map_mul,← map_prod]
  congr 1
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  ring

/-- **Every site has a black dart**: it has a dart (the input covers its sites), and the rotation
at a site changes the face colour. -/
theorem seed_live (x : Input D) : ∀ v, siteBlacks x v ≠ [] := by
  intro v
  obtain ⟨d,host⟩ := x.val.property.2 v
  by_cases black : computedCheckerboardBit (board D x) d = true
  · exact List.ne_nil_of_mem ((mem_siteBlacks x v d.val).mpr ⟨d.isLt,black,host⟩)
  · have rb : computedCheckerboardBit (board D x) ((board D x).rotation d) = true := by
      rw [black_rotation x d]
      simpa using black
    have hh := (host_rotation x d).trans host
    generalize (board D x).rotation d = r at rb hh
    exact List.ne_nil_of_mem ((mem_siteBlacks x v r.val).mpr ⟨r.isLt,rb,hh⟩)

end SymPlGH.Record.Direct
