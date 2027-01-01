module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeSyntax
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePasses
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeActionLinear

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readings of the diagrams of the whole lifts are neutral

Lemma 15.16 (the lifted products, units and crossings pass the whole lifts; the projection rule; the scalars on
the words).

Every whole type passes the passage of another type through a physical word, by cabling the mixed braid
(`WholeLifts.passes_passPhys`), and it passes the products and the crossings of the types (`WholeLifts.passes_mul`,
`WholeLifts.passes_cross`). Hence the products, the units and the crossings of the whole types are neutral maps
(`WholeLifts.neutralMap_mul`, `WholeLifts.neutralMap_unit`, `WholeLifts.neutralMap_cross`). A cut by a scalar keeps
the neutral maps, so the physical reading of every diagram is a neutral map (`WholeLifts.neutralMap_phys`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- Neutral maps up to equalities of the words of whole types. -/
theorem neutralMap_of_heq {U₁ U₁' U₂ U₂' : List W.T} (h1 : U₁ = U₂) (h2 : U₁' = U₂')
    {f : R.OMap (W.wword U₁) (W.wword U₁')} {g : R.OMap (W.wword U₂) (W.wword U₂')} (hfg : HEq f g)
    (hf : W.NeutralMap f) : W.NeutralMap g := by
  subst h1 h2
  cases eq_of_heq hfg
  exact hf

section Laws

variable (hW : W.Laws)
include hW

/-- **Every whole type passes the passage of another type through a physical word**: the mixed braid, cabled over
the letters of the word. -/
theorem passes_passPhys (s t : W.T) : ∀ w : List (Fin R.letters), W.PassesMap s (W.passPhys t w)
  | [] => passes_ocast _ _ (passes_proj hW s t)
  | c :: w => by
    rw [passPhys_cons]
    exact passes_ocast _ _ (passes_ocomp hW (obimod_otensor (obimod_oid laws _) (obimod_passPhys hW t w))
      (obimod_passHead hW t c w)
      (passes_otensor hW (obimod_oid laws _) (obimod_passPhys hW t w) (passes_oid hW s _) (passes_passPhys s t w))
      (passes_ocast _ _ (passes_otensor hW (hW.obimod_pass t c) (obimod_oid laws _) (passes_pass hW s t c)
        (passes_oid hW s _))))

/-- **Every whole type passes the product of a type**: the naturality of its passage for the product. -/
theorem passes_mul (s t : W.T) : W.PassesMap s (W.mul t) := by
  unfold PassesMap
  have e1 : otensor laws (W.proj s) (W.mul t) = ocomp laws (otensor laws (oid laws (W.word s)) (W.mul t))
      (otensor laws (W.proj s) (oid laws (W.word t ++ W.word t))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj s) (hW.obimod_mul t),
      ocomp_oid_left laws _ (hW.obimod_proj s).1, ocomp_oid_right]
  have e2 : otensor laws (W.mul t) (W.proj s) = ocomp laws (otensor laws (W.mul t) (oid laws (W.word s)))
      (otensor laws (oid laws (W.word t ++ W.word t)) (W.proj s)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (hW.obimod_proj s).1]
  rw [e1, e2, ocomp_assoc, hW.pass_natural_mul, ← ocomp_assoc, passPhys_proj hW, ← ocomp_assoc, passPhys_range hW]

/-- **Every whole type passes the crossing of two types**: the crossing is the passage of the first type through the
word of the second, on the ranges. -/
theorem passes_cross (s t t' : W.T) : W.PassesMap s (W.cross t t') := by
  rw [cross_eq_pass hW]
  exact passes_ocomp hW (obimod_passPhys hW t _) (obimod_otensor (hW.obimod_proj t) (hW.obimod_proj t'))
    (passes_passPhys hW s t _) (passes_otensor hW (hW.obimod_proj t) (hW.obimod_proj t') (passes_proj hW s t)
      (passes_proj hW s t'))

/-- **The product of a whole type is a neutral map.** -/
theorem neutralMap_mul (t : W.T) :
    W.NeutralMap (U := [t, t]) (U' := [t]) (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)) := by
  refine neutralMap_of_passes hW (obimod_ocast _ _ (hW.obimod_mul t)) ?_ ?_
    fun s => passes_ocast _ _ (passes_mul hW s t)
  · apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_projWord_single hW t)
      (heq_ocast _ _ _)).trans ?_
    exact (heq_of_eq (hW.proj_mul t)).trans (heq_ocast _ _ _).symm
  · apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _)
      (heq_projWord_pair hW t t)).trans ?_
    exact (heq_of_eq (hW.mul_proj t)).trans (heq_ocast _ _ _).symm

/-- **The unit of a whole type is a neutral map.** -/
theorem neutralMap_unit (t : W.T) :
    W.NeutralMap (U := []) (U' := [t]) (ocast R rfl (wword_single t).symm (W.unit t)) :=
  neutralMap_of_heq rfl rfl ((heq_unitWord_single hW t).trans (heq_ocast _ _ _).symm)
    (neutralMap_unitWord_single hW t)

/-- **The crossing of two whole types is a neutral map.** -/
theorem neutralMap_cross (t t' : W.T) :
    W.NeutralMap (U := [t, t']) (U' := [t', t])
      (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t')) := by
  refine neutralMap_of_passes hW (obimod_ocast _ _ (hW.obimod_cross t t')) ?_ ?_
    fun s => passes_ocast _ _ (passes_cross hW s t t')
  · apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_projWord_pair hW t' t)
      (heq_ocast _ _ _)).trans ?_
    exact (heq_of_eq (proj_cross hW t t')).trans (heq_ocast _ _ _).symm
  · apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _)
      (heq_projWord_pair hW t t')).trans ?_
    exact (heq_of_eq (cross_proj hW t t')).trans (heq_ocast _ _ _).symm

variable {G : W.Gens} (hG : G.Laws)
include hG

/-- **The readings of the diagrams cut by a scalar are neutral maps** (Lemma 15.16: the structure maps are
neutral, and the neutral maps are kept by composition, tensor product and adjoint). -/
theorem neutralMap_phys {z : R.Reg → L.K} (hz : W.Scalar z) :
    ∀ {U V : List (Fin G.pieces)} (d : Diag G U V), W.NeutralMap (d.phys z)
  | _, _, .id _ => neutralMap_ocut hW hz (neutralMap_projWord hW _)
  | _, _, .mul a => neutralMap_ocut hW hz (neutralMap_mul hW (G.ty a))
  | _, _, .unit a => neutralMap_ocut hW hz (neutralMap_unit hW (G.ty a))
  | _, _, .symm a c => neutralMap_ocut hW hz (neutralMap_cross hW (G.ty a) (G.ty c))
  | _, _, .gen k => neutralMap_ocut hW hz (hG.val_neutral k)
  | _, _, .comp g f => neutralMap_ocomp hW (neutralMap_phys hz f) (neutralMap_phys hz g)
  | _, _, .tensor (U := U) (V := V) (U' := U') (V' := V') f g =>
      neutralMap_of_heq (List.map_append ..).symm (List.map_append ..).symm
        ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
        (neutralMap_otensor hW (neutralMap_phys hz f) (neutralMap_phys hz g))
  | _, _, .adj f => neutralMap_oadj hW (neutralMap_phys hz f)

end Laws

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
