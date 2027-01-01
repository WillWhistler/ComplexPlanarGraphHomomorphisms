module

public import SymPlGH.Evaluation.Odd.Record.PhaseAction
public import SymPlGH.Evaluation.Odd.Record.GramZero
public import SymPlGH.Evaluation.Odd.Record.ScalarInput
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.SameTransportPiece

/-!
# Section 15.4, the matrices at a cut: the calculus at a cut and its descent to a finer member

The matrices at a cut `e` (step "Cuts and matrices" before Theorem 15.20) are read on the operators that commute
with the two actions, cut by `e`; the closed diagrams of the calculus are numbers on `e`, and the matrix at `e`
vanishes only if `eX = 0`. A cut is a sum of finer members (the atoms of the scalars of the whole lifts); cutting by
one of them, `a ≤ e`, is faithful on the calculus at `e`, so the matrices read at `e` are those read at `a`.

* `CutCalculus A e`: maps between neutral words cut by `e`, compressed, bimodule maps, containing the cut structure
  maps and closed under composition, tensor product and adjoint, whose closed maps are numbers on `e`, with an
  injective bending of the last letter of the source to the target, commuting with the central cuts.
* `CutCalculus.cut_injective`: **cutting by a nonzero central projection `a ≤ e` is faithful on the calculus**.
* `CutDescent C K`: a member `C` at `a ≤ e` to which the cut by `a` carries the calculus at `e`, as a monoidal functor;
  `PhaseComp.toCut`: **the member at the cut `e`**, its maps the calculus at `e`, its matrix the matrix at `a` of the
  cut by `a` (`toCut_omega_cplx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {S : VerShared R laws}

theorem ocut_ocast_eq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (z : R.Reg → L.K)
    (f : R.OMap u v) : ocut R z (ocast R hu hv f) = ocast R hu hv (ocut R z f) := by
  subst hu; subst hv; rfl

/-- **The calculus at a cut** `e`: maps between the neutral words of words of pieces, cut by `e`, compressed by the
neutral projections, bimodule maps, containing the cut structure maps, closed under composition, tensor product and
adjoint; its closed maps are numbers on `e`; and a bending of the last letter of the source of its maps to the end
of the target, linear, injective on the calculus, into the calculus, commuting with the central cuts. -/
structure CutCalculus (A : PhaseAction S) (e : R.Reg → L.K) where
  maps : ∀ U V : List (Fin S.pieces), Submodule L.K (R.OMap (A.nw U) (A.nw V))
  cut : ∀ {U V} f, f ∈ maps U V → ocut R e f = f
  proj : ∀ {U V} f, f ∈ maps U V → ocomp laws (A.projWord V) (ocomp laws f (A.projWord U)) = f
  bimodule : ∀ {U V} f, f ∈ maps U V → R.OBimod laws f
  id_mem : ∀ U, ocut R e (A.projWord U) ∈ maps U U
  mul_mem : ∀ a, ocut R e (A.mul a) ∈ maps [a, a] [a]
  unit_mem : ∀ a, ocut R e (A.unit a) ∈ maps [] [a]
  symm_mem : ∀ a c, ocut R e (A.symm a c) ∈ maps [a, c] [c, a]
  comp_mem : ∀ {U V W} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw V) (A.nw W)),
    f ∈ maps U V → g ∈ maps V W → ocomp laws g f ∈ maps U W
  tensor_mem : ∀ {U V U' V'} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw U') (A.nw V')),
    f ∈ maps U V → g ∈ maps U' V' →
      ocast R (A.nw_append U U').symm (A.nw_append V V').symm (otensor laws f g) ∈ maps (U ++ U') (V ++ V')
  adj_mem : ∀ {U V} (f : R.OMap (A.nw U) (A.nw V)), f ∈ maps U V → oadj laws f ∈ maps V U
  scalar : ∀ g ∈ maps [] [], ∃ c : L.K, g = c • ocut R e (A.projWord [])
  projWord_nil : A.projWord [] = ocast R A.nw_nil.symm A.nw_nil.symm (oid laws [])
  bend : ∀ V b W, R.OMap (A.nw (V ++ [b])) (A.nw W) → R.OMap (A.nw V) (A.nw (W ++ [b]))
  bend_zero : ∀ V b W, bend V b W 0 = 0
  bend_mem : ∀ {V b W} f, f ∈ maps (V ++ [b]) W → bend V b W f ∈ maps V (W ++ [b])
  bend_injective : ∀ {V b W} f, f ∈ maps (V ++ [b]) W → bend V b W f = 0 → f = 0
  bend_ocut : ∀ {V b W} {z : R.Reg → L.K}, R.IsCentral z → ∀ f,
    bend V b W (ocut R z f) = ocut R z (bend V b W f)

namespace CutCalculus

variable {A : PhaseAction S} {e : R.Reg → L.K} (K : CutCalculus A e)

/-- **A state of the calculus killed by the cut by `a` is zero**: its norm is `c e`, cut by `a` it is `c a = 0`. -/
theorem cut_injective_state {a : R.Reg → L.K} (ha : R.IsCentral a) (hae : R.prod a e = a) (ha0 : a ≠ 0)
    {W : List (Fin S.pieces)} (f : R.OMap (A.nw []) (A.nw W)) (hf : f ∈ K.maps [] W) (h0 : ocut R a f = 0) :
    f = 0 := by
  have hb := obimod_oadj laws (K.bimodule f hf)
  have hg : ocomp laws (oadj laws f) f ∈ K.maps [] [] := K.comp_mem _ _ hf (K.adj_mem f hf)
  obtain ⟨c, hc⟩ := K.scalar _ hg
  have hcut : ocut R a (ocomp laws (oadj laws f) f) = 0 := by
    rw [← ocomp_ocut_right laws ha _ _ hb.1 hb.2.1, h0, ocomp_zero_right]
  rw [hc, ocut_smul, ocut_ocut laws, hae, K.projWord_nil, ocut_ocast_eq] at hcut
  have hc0 : c = 0 := by
    by_contra hne
    have h1 := (smul_eq_zero.mp hcut).resolve_left hne
    have hcast : ∀ {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (X : R.OMap u v),
        ocast R hu hv X = 0 → X = 0 := by
      intro u v u' v' hu hv X hX; subst hu; subst hv; exact hX
    exact VerificationInput.ocut_oid_nil_ne_zero laws ha0 (hcast _ _ _ h1)
  rw [hc0, zero_smul] at hc
  exact eq_zero_of_oadj_ocomp_eq_zero (K.bimodule f hf).1 hc

/-- **Cutting by a nonzero central projection below `e` is faithful on the calculus at `e`**: a map `f` of the
calculus with `a f = 0` is zero. Bending the letters of its source one by one gives a state of the calculus killed by
`a`; its norm `x^* x` is a number `c` on `e`, cut by `a` it is `c a = 0`, so `c = 0`, `x = 0`, and the bends being
injective, `f = 0`. -/
theorem cut_injective {a : R.Reg → L.K} (ha : R.IsCentral a) (hae : R.prod a e = a) (ha0 : a ≠ 0)
    {U V : List (Fin S.pieces)} (f : R.OMap (A.nw U) (A.nw V)) (hf : f ∈ K.maps U V) (h0 : ocut R a f = 0) :
    f = 0 := by
  induction U using List.reverseRecOn generalizing V with
  | nil => exact K.cut_injective_state ha hae ha0 f hf h0
  | append_singleton U b ih =>
    refine K.bend_injective f hf (ih _ (K.bend_mem f hf) ?_)
    rw [← K.bend_ocut ha, h0, K.bend_zero]

end CutCalculus

/-- The cut by a central element, as a linear map of opened maps. -/
def ocutLin (z : R.Reg → L.K) (u v : List (Fin R.letters)) : R.OMap u v →ₗ[L.K] R.OMap u v where
  toFun := ocut R z
  map_add' := ocut_add z
  map_smul' c f := ocut_smul z c f

/-- **A member below a cut, reached from the calculus at the cut**: the member `C` lies below `e`, `e` is a central
self-adjoint idempotent below the corner, the cut by the component of `C` carries the calculus at `e` to the actual maps
of `C`, and it carries tensor products to tensor products. -/
structure CutDescent {A : PhaseAction S} {e : R.Reg → L.K} (C : PhaseComp A) (K : CutCalculus A e) : Prop where
  comp_le : R.prod C.comp e = C.comp
  e_central : R.IsCentral e
  e_idem : R.prod e e = e
  e_star : R.star e = e
  e_corner : R.prod e A.corner = e
  maps_to : ∀ {U V} f, f ∈ K.maps U V → ocut R C.comp f ∈ C.actual U V
  tensor : ∀ {U V U' V'} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw U') (A.nw V')),
    f ∈ K.maps U V → g ∈ K.maps U' V' →
      ocut R C.comp (ocast R (A.nw_append U U').symm (A.nw_append V V').symm (otensor laws f g)) =
        ocast R (A.nw_append U U').symm (A.nw_append V V').symm
          (otensor laws (ocut R C.comp f) (ocut R C.comp g))

namespace CutDescent

variable {A : PhaseAction S} {e : R.Reg → L.K} {C : PhaseComp A} {K : CutCalculus A e} (D : CutDescent C K)

include D in
theorem ocut_cut {u v : List (Fin R.letters)} (X : R.OMap u v) : ocut R C.comp (ocut R e X) = ocut R C.comp X := by
  rw [ocut_ocut laws, D.comp_le]

include D in
theorem cutProj_ne_zero : e ≠ 0 := by
  intro h
  apply C.comp_ne_zero
  rw [← D.comp_le, h, prod_zero_right']

include D in
theorem ocut_ocomp_member {U V W : List (Fin S.pieces)} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw V) (A.nw W))
    (hg : g ∈ K.maps V W) :
    ocut R C.comp (ocomp laws g f) = ocomp laws (ocut R C.comp g) (ocut R C.comp f) := by
  have hb := C.actual_bimodule _ (D.maps_to g hg)
  rw [ocomp_ocut_right laws C.comp_central _ _ hb.1 hb.2.1, ocut_ocomp laws C.comp (ocut R C.comp g) f,
    ocut_ocut laws, C.comp_idem, ocut_ocomp laws]

omit D in
theorem ocut_oadj_cut {U V : List (Fin S.pieces)} (f : R.OMap (A.nw U) (A.nw V)) (hf : f ∈ K.maps U V) :
    ocut R C.comp (oadj laws f) = oadj laws (ocut R C.comp f) := by
  rw [oadj_ocut laws C.comp_central f (K.bimodule f hf).2.1, C.comp_star]

include D in
theorem cut_injective {U V : List (Fin S.pieces)} (f : R.OMap (A.nw U) (A.nw V))
    (hf : f ∈ K.maps U V) (h0 : ocut R C.comp f = 0) : f = 0 :=
  K.cut_injective C.comp_central D.comp_le C.comp_ne_zero f hf h0

end CutDescent

namespace PhaseComp

variable {A : PhaseAction S} {e : R.Reg → L.K} (C : PhaseComp A) (K : CutCalculus A e)

theorem omega_comp_cplx_cut (U V : List (Fin S.pieces)) (f : R.OMap (A.nw U) (A.nw V)) :
    ((C.omega U V).comp (cplxLin (ocutLin C.comp (A.nw U) (A.nw V)))) (cplx f) =
      C.omega U V (cplx (ocut R C.comp f)) := by
  rw [LinearMap.comp_apply, cplxLin_map]
  rfl

/-- **The member at the cut `e`**, by descent from a member `C` below it: its actual maps are the calculus at `e`, its
matrix of a map is the matrix at `C` of its cut by the component of `C`. -/
def toCut (D : CutDescent C K) : PhaseComp A where
  comp := e
  comp_central := D.e_central
  comp_idem := D.e_idem
  comp_star := D.e_star
  comp_ne_zero := D.cutProj_ne_zero
  comp_corner := D.e_corner
  Live := C.Live
  dead_zero p hp := D.cut_injective _ (K.id_mem [p]) (by rw [D.ocut_cut]; exact C.dead_zero p hp)
  actual := K.maps
  omega U V := (C.omega U V).comp (cplxLin (ocutLin C.comp (A.nw U) (A.nw V)))
  actual_cut _ _ f hf := K.cut f hf
  actual_proj _ _ f hf := K.proj f hf
  actual_bimodule f hf := K.bimodule f hf
  id_mem := K.id_mem
  mul_mem := K.mul_mem
  unit_mem := K.unit_mem
  symm_mem := K.symm_mem
  comp_mem := K.comp_mem
  tensor_mem := K.tensor_mem
  adj_mem := K.adj_mem
  omega_comp f g hf hg := by
    rw [omega_comp_cplx_cut, omega_comp_cplx_cut, omega_comp_cplx_cut, D.ocut_ocomp_member f g hg]
    exact C.omega_comp _ _ (D.maps_to f hf) (D.maps_to g hg)
  omega_id U hU := by
    rw [omega_comp_cplx_cut, D.ocut_cut]
    exact C.omega_id U hU
  omega_tensor f g hf hg := by
    rw [omega_comp_cplx_cut, omega_comp_cplx_cut, omega_comp_cplx_cut, D.tensor f g hf hg]
    exact C.omega_tensor _ _ (D.maps_to f hf) (D.maps_to g hg)
  omega_adj f hf := by
    rw [omega_comp_cplx_cut, omega_comp_cplx_cut, CutDescent.ocut_oadj_cut (C := C) (K := K) f hf]
    exact C.omega_adj _ (D.maps_to f hf)
  omega_faithful_span {U V} s z hs h0 := by
    classical
    set φ := ocutLin C.comp (A.nw U) (A.nw V)
    have hinj : Set.InjOn φ (s : Set _) := by
      intro f hf g hg hfg
      have hd : f - g = 0 := D.cut_injective _ (Submodule.sub_mem _ (hs f hf) (hs g hg))
        (by rw [sub_eq_add_neg, ← neg_one_smul L.K g, ocut_add, ocut_smul]
            change φ f + (-1 : L.K) • φ g = 0
            rw [hfg, neg_one_smul, add_neg_cancel])
      exact sub_eq_zero.mp hd
    let z' : R.OMap (A.nw U) (A.nw V) → ℂ := fun g => z (Function.invFunOn φ (s : Set _) g)
    have hz' : ∀ f ∈ s, z' (φ f) = z f := fun f hf => by
      simp only [z']
      rw [hinj.leftInvOn_invFunOn hf]
    have himg : ∀ g ∈ s.image φ, g ∈ C.actual U V := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
      exact D.maps_to f (hs f hf)
    have h1 : ∑ g ∈ s.image φ, z' g • C.omega U V (cplx g) = 0 := by
      rw [Finset.sum_image fun f hf g hg h => hinj hf hg h]
      rw [← h0]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [hz' f hf, omega_comp_cplx_cut]
      rfl
    have h2 := C.omega_faithful_span (s.image φ) z' himg h1
    rw [Finset.sum_image fun f hf g hg h => hinj hf hg h] at h2
    have h3 : cplxLin φ (∑ f ∈ s, z f • cplx f) = 0 := by
      rw [map_sum, ← h2]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [map_smul, cplxLin_map, hz' f hf]
    refine cplxLin_injOn φ (K.maps U V) (fun f hf h => D.cut_injective f hf h) _ ?_ h3
    refine Submodule.sum_mem _ fun f hf => Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hs f hf, rfl⟩)
  omega_even f hf := by
    have h := C.omega_even _ (D.maps_to f hf)
    rw [← omega_comp_cplx_cut] at h
    exact h
  omega_mul a ha := by
    refine (omega_comp_cplx_cut C _ _ _).trans ?_
    rw [D.ocut_cut]
    exact C.omega_mul a ha
  omega_unit a ha := by
    refine (omega_comp_cplx_cut C _ _ _).trans ?_
    rw [D.ocut_cut]
    exact C.omega_unit a ha
  omega_symm a c ha hc := by
    refine (omega_comp_cplx_cut C _ _ _).trans ?_
    rw [D.ocut_cut]
    exact C.omega_symm a c ha hc
  unit_scalar := K.scalar

theorem toCut_comp (D : CutDescent C K) : (PhaseComp.toCut C K D).comp = e := rfl

/-- **The matrix at the cut is the matrix at the finer member of the cut map.** -/
theorem toCut_omega_cplx (D : CutDescent C K) (U V : List (Fin S.pieces))
    (f : R.OMap (A.nw U) (A.nw V)) :
    (PhaseComp.toCut C K D).omega U V (cplx f) = C.omega U V (cplx (ocut R C.comp f)) :=
  omega_comp_cplx_cut C U V f

end PhaseComp

end SymPlGH.Paper.Section15Steps
