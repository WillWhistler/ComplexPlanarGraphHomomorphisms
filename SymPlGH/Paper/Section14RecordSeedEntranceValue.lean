module

public import SymPlGH.Paper.Section14RecordSeedValue
public import SymPlGH.Paper.Section14RecordSeedMapRecords
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The value at the entrance (Lemma 14.21)

The open state of the diagram `D₀` of an instance (`entranceState`) is the unmarked seed state of the seed map of the
instance (`instSeedMap`), with the corners named by the dart before them in the rotation plus `2` (`instCn`), and the
content of the outer region multiplied by the fixed scalars taken out at the entrance (`entranceScale`): the scalar
`c_v⁻¹ λ_v` for the weight of every vertex and `e⁻¹` for each of the `|E|/2` boxes of the edges.

With the boxes of the entrance at the matrix of the datum (`EntranceValueKit`), the value of this state is
`n^{-|E|/2} Z_W(G,w)` (`value_entranceState`): the seed state contributes the constants `c_v` and `e` at the shaded
darts of the right shore, `n⁻¹` at the shaded darts of the left shore and the fields `λ_v⁻¹ w_v` of the coupons; each
edge has one shaded dart, which carries `W` between the colours of its two ends.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source
open SymPlGH.Decision.Even.Open SymPlGH.Source.Rows
open scoped BigOperators

/-! ## A state with its outer map multiplied by a scalar -/

/-- The state with its outer map multiplied by `c`. -/
def _root_.SymPlGH.Decision.Even.Open.OState.scaleOuter {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (c : ℂ) : OState Dt :=
  { st with outerMap := fun l => c * st.outerMap l }

theorem _root_.SymPlGH.Decision.Even.Open.OState.value_scaleOuter (Kt : OpenKit) {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (c : ℂ)
    (m₁ m₂ : ℕ) : (st.scaleOuter c).value Kt m₁ m₂ = c * st.value Kt m₁ m₂ := by
  have hint : ∀ κ ℓ, (st.scaleOuter c).frame.integrand Kt κ ℓ = c * st.frame.integrand Kt κ ℓ := by
    intro κ ℓ
    simp only [Frame.integrand, Frame.outerVal, OState.frame, OState.scaleOuter, Frame.vertexProd, Frame.hostProd,
      Frame.regionProd, Frame.outerReading, OState.deco]
    ring
  simp only [OState.value, Frame.value]
  rw [← sumVars_mul_left]
  refine sumVars_congr _ _ _ _ _ fun κ => ?_
  rw [← sumVars_mul_left]
  refine sumVars_congr _ _ _ _ _ fun ℓ => ?_
  exact hint κ ℓ

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} (EK : EntKit Kt) (vcp : PublicExteriorSite (seedGraph x) → VCoupon) (K : RecordKit)

attribute [local irreducible] rotP pairP halfDegree

/-- **The names of the corners**: the dart before the corner in the rotation, plus `2`. -/
def instCn (d : (instSeedMap x).D) : ℕ := ((rotP x)⁻¹ (sdart x d)).val + 2

theorem instCn_naming : (instSeedMap x).CornerNaming (instCn x) where
  inj d d' h := by
    have h' : (rotP x)⁻¹ (sdart x d) = (rotP x)⁻¹ (sdart x d') := Fin.ext (by unfold instCn at h; omega)
    exact (sdart x).injective ((rotP x)⁻¹.injective h')
  ne_markOne d := by unfold instCn markOne; omega
  ne_markTwo d := by unfold instCn markTwo; omega

/-- **The fixed scalars taken out at the entrance**, as one scalar. -/
def entranceScale : ℂ := ((entranceScalars C x wt).map K.const).prod

/-- **The open state of the diagram `D₀`**: the unmarked seed state of the instance with its outer content multiplied
by the fixed scalars of the entrance. -/
def entranceState : OState (instSeedMap x).D :=
  ((instSeedMap x).ustate EK vcp (instCn x)).scaleOuter (entranceScale C x wt K)

/-- **The boxes of the entrance at the matrix of the datum** (Lemma 14.21): the identities (E1) to (E4) of the
entrance boxes and of the box of every vertex, the Hadamard matrix of the kit the matrix `W` of the datum, the weight
of every vertex a nonzero multiple `λ_v` of the field of its box, and the fixed scalars of the entrance `c_v⁻¹ λ_v`
for the weight of a vertex and `e⁻¹` for the box of an edge. -/
structure EntranceValueKit (letters : List ℕ) : Prop where
  laws : EK.Laws letters
  mate : ∀ s, ∀ y : Letter, y.1 ∈ letters → ∀ j i a b, Kt.pass s (y.1, !y.2) j i a b = Kt.pass s y i j b a
  vlaw : ∀ v, (vcp v).Law EK (shoreSide v)
  grades : ∀ v, ChainGrades EK.N ((instSeedMap x).gr EK vcp v) (halfDegree x v)
  hadamard : Kt.H.IsHadamard
  q_eq : Kt.q = n
  H_eq : ∀ a b : Fin Kt.q,
    Kt.H a b = D.presentation.field.complexEmbedding (D.presentation.block (Fin.cast q_eq a) (Fin.cast q_eq b))
  weight : ∃ lam : PublicExteriorSite (seedGraph x) → ℂ, ∀ v,
    (∀ c : Fin n, D.presentation.field.complexEmbedding (siteMarks x v c) = lam v * (vcp v).field c.val) ∧
      K.const (C.vscalar (wt v)) = ((vcp v).const)⁻¹ * lam v
  edge : K.const C.escalar = EK.econst⁻¹
  const_ne : ∀ v, (vcp v).const ≠ 0
  econst_ne : EK.econst ≠ 0
  n_pos : 0 < n

/-! ## The black darts -/

theorem mem_blacks_iff (b : IDart x) :
    b ∈ ((instSeedMap x).blacks.flatten.map (sdart x)) ↔ icol x b = true := by
  have hrec := instSeedMap_records x
  constructor
  · intro hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp hd
    rw [← colour_instSeedMap]
    exact (hrec.blackCycle L hL).2 d hdL
  · intro hb
    refine List.mem_map.mpr ⟨(sdart x).symm b, ?_, Equiv.apply_symm_apply _ _⟩
    obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp (hrec.face_cover ((sdart x).symm b))
    have hc : (instSeedMap x).C.faceColour ((sdart x).symm b) = true := by
      rw [colour_instSeedMap, Equiv.apply_symm_apply]; exact hb
    rcases List.mem_append.mp hL with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_flatten.mpr ⟨L, h, hdL⟩
      · have := (hrec.whiteCycle L h).2 _ hdL
        rw [hc] at this; exact absurd this (by decide)
    · have := (hrec.outerCycle L h).2 _ hdL
      rw [hc] at this; exact absurd this (by decide)

theorem blacks_nodup : ((instSeedMap x).blacks.flatten.map (sdart x)).Nodup := by
  have h := (instSeedMap_records x).faceNodup
  rw [List.flatten_append, List.flatten_append] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).1.map (sdart x).injective

/-- **A product over the black darts of the seed map is a product over the black darts of the map.** -/
theorem prod_blacks (g : IDart x → ℂ) :
    (((instSeedMap x).blacks.flatten.map (sdart x)).map g).prod =
      ∏ b ∈ Finset.univ.filter (fun b : IDart x => icol x b = true), g b := by
  classical
  rw [← List.prod_toFinset g (blacks_nodup x)]
  congr 1
  ext b
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_blacks_iff x b

/-! ## The ends of a black dart -/

/-- The end of a black dart at the left shore. -/
def lEndI (b : IDart x) : PublicExteriorSite (seedGraph x) :=
  if shoreSide (ihost x b) then ihost x (pairP x b) else ihost x b

/-- The end of a black dart at the right shore. -/
def rEndI (b : IDart x) : PublicExteriorSite (seedGraph x) :=
  if shoreSide (ihost x b) then ihost x b else ihost x (pairP x b)

theorem right_fst (d : (instSeedMap x).D) : ((instSeedMap x).right d).1 = ihost x (pairP x (sdart x d)) :=
  (host_sdart x ((instSeedMap x).S.right d)).symm.trans (congrArg (ihost x) (sdart_right x d))

theorem lEnd_sdart (d : (instSeedMap x).D) : (instSeedMap x).lEnd d = lEndI x (sdart x d) := by
  unfold SeedMap.lEnd lEndI
  rw [instSeedMap_shore, right_fst, host_sdart]

theorem rEnd_sdart (d : (instSeedMap x).D) : (instSeedMap x).rEnd d = rEndI x (sdart x d) := by
  unfold SeedMap.rEnd rEndI
  rw [instSeedMap_shore, right_fst, host_sdart]

theorem ihost_pairP_face (b : IDart x) : ihost x (pairP x b) = publicBlockFaceHost (seedGraph x)
    ((publicBlockFaceMap (seedGraph x)).faceRotation b) := by
  rw [pairP_apply, SeedMap.faceRotation_eq, host_rotation]

/-- **The ends of a black dart are the ends of its edge.** -/
theorem ends_black (b : IDart x) :
    lEndI x b = Sum.inl (edgeLeft x (publicBlockFaceEdge (seedGraph x) b)) ∧
      rEndI x b = Sum.inr (edgeRight x (publicBlockFaceEdge (seedGraph x) b)) := by
  have ends := publicBlockFaceHosts_endpoints (seedGraph x) b
  dsimp only at ends
  rw [← ihost_pairP_face] at ends
  unfold lEndI rEndI
  by_cases odd : b.val % 2 = 1
  · rw [if_pos odd] at ends
    obtain ⟨h1, h2⟩ := Prod.mk.inj ends
    have e1 : ihost x b = Sum.inl (edgeLeft x (publicBlockFaceEdge (seedGraph x) b)) := h1
    have e2 : ihost x (pairP x b) = Sum.inr (edgeRight x (publicBlockFaceEdge (seedGraph x) b)) := h2
    rw [e1, e2]
    exact ⟨rfl, rfl⟩
  · rw [if_neg odd] at ends
    obtain ⟨h1, h2⟩ := Prod.mk.inj ends
    have e1 : ihost x b = Sum.inr (edgeRight x (publicBlockFaceEdge (seedGraph x) b)) := h1
    have e2 : ihost x (pairP x b) = Sum.inl (edgeLeft x (publicBlockFaceEdge (seedGraph x) b)) := h2
    rw [e1, e2]
    exact ⟨rfl, rfl⟩

/-- **A product over the black darts is a product over the edges.** -/
theorem prod_black_edges (F : PublicExteriorSite (seedGraph x) → PublicExteriorSite (seedGraph x) → ℂ) :
    ∏ b ∈ Finset.univ.filter (fun b : IDart x => icol x b = true), F (lEndI x b) (rEndI x b) =
      ∏ e : Fin (seedGraph x).val.edges.length, F (Sum.inl (edgeLeft x e)) (Sum.inr (edgeRight x e)) := by
  classical
  rw [Finset.prod_subtype (Finset.univ.filter (fun b : IDart x => icol x b = true))
    (p := fun b : IDart x => computedCheckerboardBit (publicBlockFaceMap (seedGraph x)) b = true)
    (fun b => by simp) (fun b => F (lEndI x b) (rEndI x b))]
  refine Fintype.prod_equiv (seedBlackEquiv x) _ _ fun b => ?_
  obtain ⟨h1, h2⟩ := ends_black x b.val
  have he : seedBlackEquiv x b = publicBlockFaceEdge (seedGraph x) b.val := rfl
  rw [h1, h2, he]

/-- **The shaded darts of the right shore number `|E|/2`, and so do those of the left shore.** -/
theorem card_black_shore (s : Bool) :
    ((Finset.univ.filter (fun b : IDart x => icol x b = true)).filter
      fun b => shoreSide (ihost x b) = s).card = edges D x / 2 := by
  have h := two_mul_card_shoreColour x s
  have e : ((Finset.univ.filter (fun b : IDart x => icol x b = true)).filter
      fun b => shoreSide (ihost x b) = s) = shoreColour x s true := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shoreColour]
    have : shoreSide (ihost x b) = (publicBlockFaceHost (seedGraph x) b).isRight := by
      show shoreSide (publicBlockFaceHost (seedGraph x) b) = _
      cases publicBlockFaceHost (seedGraph x) b <;> rfl
    rw [this]
    exact and_comm
  rw [e]
  omega

theorem prod_shore_blacks (a b' : ℂ) :
    ((instSeedMap x).blacks.flatten.map fun d => if (instSeedMap x).shore d.1 then a else b').prod =
      a ^ (edges D x / 2) * b' ^ (edges D x / 2) := by
  classical
  have e : ((instSeedMap x).blacks.flatten.map fun d => if (instSeedMap x).shore d.1 then a else b') =
      ((instSeedMap x).blacks.flatten.map (sdart x)).map fun c => if shoreSide (ihost x c) then a else b' := by
    rw [List.map_map]
    refine List.map_congr_left fun d _ => ?_
    simp only [Function.comp_apply, instSeedMap_shore, host_sdart]
    by_cases h : shoreSide d.fst = true <;> simp [h]
  rw [e, prod_blacks, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 := card_black_shore x true
  have h2 := card_black_shore x false
  have e2 : ((Finset.univ.filter (fun b : IDart x => icol x b = true)).filter
      fun b => ¬ shoreSide (ihost x b) = true) =
      ((Finset.univ.filter (fun b : IDart x => icol x b = true)).filter fun b => shoreSide (ihost x b) = false) := by
    ext b; simp
  rw [e2, h1, h2]

theorem prod_seedSites (f : PublicExteriorSite (seedGraph x) → ℂ) : ((seedSites x).map f).prod = ∏ v, f v := by
  classical
  rw [← List.prod_toFinset f (seedSites_nodup x)]
  congr 1
  ext v
  simp [mem_seedSites]

theorem entranceScale_eq (lam : PublicExteriorSite (seedGraph x) → ℂ)
    (hl : ∀ v, K.const (C.vscalar (wt v)) = ((vcp v).const)⁻¹ * lam v) (he : K.const C.escalar = EK.econst⁻¹) :
    entranceScale C x wt K = (∏ v, ((vcp v).const)⁻¹ * lam v) * (EK.econst⁻¹) ^ (edges D x / 2) := by
  unfold entranceScale entranceScalars
  rw [List.map_append, List.prod_append, List.map_map, List.map_replicate, List.prod_replicate, he]
  congr 1
  rw [← prod_seedSites]
  congr 1
  exact List.map_congr_left fun v _ => hl v

/-- **The value at the entrance** (Lemma 14.21): `Z_W(G,w) = n^{|E|/2}` times the value of the open state of the
diagram `D₀`. -/
theorem value_entranceState {letters : List ℕ} (hK : EntranceValueKit C x wt EK vcp K letters) :
    value D x = (n : ℂ) ^ (edges D x / 2) * uvalue Kt (entranceState C x wt EK vcp K) := by
  obtain ⟨lam, hlam⟩ := hK.weight
  have hu := SeedMap.uvalue_ustate (instSeedMap x) EK vcp (instCn x) (instSeedMap_ugood x) (instCn_naming x) hK.laws
    hK.mate hK.vlaw hK.grades hK.hadamard 0 0
  unfold uvalue entranceState
  rw [OState.value_scaleOuter, hu, entranceScale_eq C x wt EK vcp K lam (fun v => (hlam v).2) hK.edge]
  unfold SeedMap.seedConst SeedMap.umapSum
  rw [prod_shore_blacks, value, fieldedValue_sites, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine (Fintype.sum_equiv ((Equiv.refl _).arrowCongr (finCongr hK.q_eq)) _ _ fun xs => ?_).symm
  set B : ℂ := ∏ e : Fin (seedGraph x).val.edges.length,
    D.presentation.field.complexEmbedding (D.presentation.block
      (Fin.cast hK.q_eq (xs (Sum.inl (edgeLeft x e)))) (Fin.cast hK.q_eq (xs (Sum.inr (edgeRight x e))))) with hB
  have hH : ((instSeedMap x).blacks.flatten.map fun d => Kt.H (xs ((instSeedMap x).lEnd d))
      (xs ((instSeedMap x).rEnd d))).prod = B := by
    have e : ((instSeedMap x).blacks.flatten.map fun d => Kt.H (xs ((instSeedMap x).lEnd d))
        (xs ((instSeedMap x).rEnd d))) =
        ((instSeedMap x).blacks.flatten.map (sdart x)).map fun c => Kt.H (xs (lEndI x c)) (xs (rEndI x c)) := by
      rw [List.map_map]
      refine List.map_congr_left fun d _ => ?_
      simp only [Function.comp_apply, lEnd_sdart, rEnd_sdart]
    rw [e, prod_blacks, prod_black_edges x (fun u w => Kt.H (xs u) (xs w)), hB]
    exact Finset.prod_congr rfl fun e _ => hK.H_eq _ _
  have hF : ∀ v, D.presentation.field.complexEmbedding (siteMarks x v (Fin.cast hK.q_eq (xs v))) =
      lam v * (vcp v).field (xs v).val := fun v => (hlam v).1 _
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Equiv.refl_symm, Function.comp_apply, id, finCongr_apply, map_mul,
    map_prod, hF]
  rw [hH, ← hB]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hK.n_pos.ne'
  have hq : (Kt.q : ℂ) = n := by exact_mod_cast hK.q_eq
  rw [hq]
  have hc : (∏ v, ((vcp v).const)⁻¹ * lam v) * ∏ v, (vcp v).const = ∏ v, lam v := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    field_simp [hK.const_ne v]
  have he : (EK.econst⁻¹) ^ (edges D x / 2) * EK.econst ^ (edges D x / 2) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hK.econst_ne, one_pow]
  have hnn : (n : ℂ) ^ (edges D x / 2) * ((n : ℂ)⁻¹) ^ (edges D x / 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hn, one_pow]
  calc _ = ((n : ℂ) ^ (edges D x / 2) * ((n : ℂ)⁻¹) ^ (edges D x / 2)) *
        ((EK.econst⁻¹) ^ (edges D x / 2) * EK.econst ^ (edges D x / 2)) *
        ((∏ v, ((vcp v).const)⁻¹ * lam v) * ∏ v, (vcp v).const) * ((∏ v, (vcp v).field (xs v).val) * B) := by ring
    _ = _ := by rw [hnn, he, hc, Finset.prod_mul_distrib]; ring

end Instance

end SymPlGH.Paper.Section14Record
