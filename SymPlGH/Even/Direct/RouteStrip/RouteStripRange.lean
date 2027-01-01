module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripPieces
public import SymPlGH.Even.Direct.Route.RouteIslandTD
public import SymPlGH.Even.Direct.Route.RouteRailNatural
public import SymPlGH.Even.Support.GateDual
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTyped
public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Even.Direct.Route.RouteMemoHandle

/-!
# The range of the strip gates at the typed datum of the route

See Lemma 14.32: the local transport `D` is unitary between these spaces on the selected lines, the gate by
Lemma 14.24 and the passage by Lemma 13.27. So `T_c` is a unitary image of the column
`t_b` tensored with a nonzero map; see also Lemma 14.37 (the gate of a letter on the enlarged leg), Theorem 14.1 and
Lemmas 14.23 and 14.24 (the magic laws), and Lemma 13.25.

The typed images of the pieces of the gate of a letter at a right lift are coupons of the typed datum: the typed cup
and cap of a letter are the cup and cap coupons of its typed letter (`sigma_typedImage_cupL`, `sigma_typedImage_capL`),
and the typed passage of a rail is the typed coupon of the passage on the typed words (`sigma_typedImage_rotC`). So the
typed cups and caps read one slot at their two legs, the typed readers at two different slots kill the typed cup, the
readers at one slot factor through it on the lines, and the typed passages carry the reader of the passed letter
(`outEqProp_typedCupL`, `inEqProp_typedCapL`, `killProp_typedCupL`, `factorProp_typedCupL`, `squareProp_typedRotC`).
The passages of the rails through an old letter have values with right inverses by the unitarity of the magic blocks in
both orders (`value_leftPass_rightInv`, `value_rotC_rightInv`, `value_rightPass_rightInv`), and so do their typed images
at the unit (`rightInvProp_of_value`).

Hence the range and the kill hold at the typed gate of a letter on the leg of a shore (`typedLegGate_selOn_range`,
`typedLegGate_selOn_kill`). At a matched pair the typed strip gate of the route is that gate, with its words
(`RouteIslandC.sigma_tdGate_legW`), the far and dual letters of its output being the typed letter and its dual
(`RouteIslandC.tdGate_letters`); so the summed readers of the selected words of its output with the far letter at `sf`
and the dual letter at `sd` factor through it when `sd = sf` (`RouteIslandC.tdGate_selOn_range`, the hypothesis `hZ`
of `MultLines.compP_eq_zero_of_endRange`) and kill it when `sd ≠ sf` (`RouteIslandC.tdGate_selOn_kill`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Casts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- The typed image of an expression retyped at its target, with its words. -/
theorem sigma_typedImage_castTarget (ρ : H) {u v v' : List (Fin n)} (hv : v = v') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castTarget hv e)) (h' : Expr.Untwisted T.σ e) :
    (⟨_, _, LiftedLetters.typedImage I ρ (castTarget hv e) h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ e h'⟩ := by
  subst hv
  rfl

/-- The typed image of an expression retyped at its source, with its words. -/
theorem sigma_typedImage_castSource (ρ : H) {u u' v : List (Fin n)} (hu : u = u') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castSource hu e)) (h' : Expr.Untwisted T.σ e) :
    (⟨_, _, LiftedLetters.typedImage I ρ (castSource hu e) h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ e h'⟩ := by
  subst hu
  rfl

end Casts

section Pair

/-- **A right inverse between two-letter words from the index values**: when the entries of a matrix are a function
`F` of the values of its indices and `∑ F F' = δ`, the matrix of `F'` is a right inverse. -/
theorem pair_mul_of_sum {K : Type} [CommRing K] {n : ℕ} {dim : Fin n → ℕ} {a b c d : Fin n}
    (M : Matrix (WordIdx dim [c, d]) (WordIdx dim [a, b]) K) (F F' : ℕ → ℕ → ℕ → ℕ → K)
    (hM : ∀ o i, M o i = F o.1.val o.2.1.val i.1.val i.2.1.val)
    (hF : ∀ (o₁ o₁' : Fin (dim c)) (o₂ o₂' : Fin (dim d)),
      ∑ i₁ : Fin (dim a), ∑ i₂ : Fin (dim b), F o₁.val o₂.val i₁.val i₂.val * F' i₁.val i₂.val o₁'.val o₂'.val =
        if o₁ = o₁' ∧ o₂ = o₂' then 1 else 0) :
    M * Matrix.of (fun (i : WordIdx dim [a, b]) (o : WordIdx dim [c, d]) =>
      F' i.1.val i.2.1.val o.1.val o.2.1.val) = 1 := by
  ext ⟨o₁, o₂, u⟩ ⟨o₁', o₂', u'⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hM, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [hF o₁ o₁' o₂ o₂']
  cases u
  cases u'
  simp [Prod.ext_iff]

end Pair

section Passages

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {T : ReplayTable L.K} {sh : Bool} {rotIdx : Letter → Fin C.coupons}
  {rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (rotTable : ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx z) o i = rotRailEntry T sh z o i)
  (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)
  (hA : T.L.strand sh ∈ κ.names)

include hf rotTable hdim hA in
/-- **The left rail passing an old letter is invertible** (Theorem 14.1 and Lemma 14.24): its value,
the strand block of the
letter at the output `[a', k]` and the input `[i, a]`, has a right inverse by the unitarity of the magic blocks. -/
theorem value_leftPass_rightInv (y : Letter) (hyN : y.1 ∈ κ.names) (hold : y.1 ∈ T.oldLetters) :
    ∃ g : Matrix (WordIdx (C.datum f conj).letterDim [loD C f conj (T.L.strand sh, true), loD C f conj y])
        (WordIdx (C.datum f conj).letterDim [loD C f conj y, loD C f conj (T.L.strand sh, true)]) L.K,
      Expr.value (C.datum f conj).letterDim (C.datum f conj).signatureMat (leftPass (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj) y) * g = 1 := by
  have hrep := mapRep_leftPass (lo := loD C f conj) (A := T.L.strand sh) (rot := rotC C f conj T sh rotIdx rotIn rotOut)
    (cup := cupL C f conj) (cap := capL C f conj) (T.pass sh)
    (fun b => C.dim_lo_dualLetter (f := f) (conj := conj) b) (fun x => x ∈ κ.names)
    (fun z hz => mapRep_rotC hf rotTable z hz) (fun b => mapRep_cupL hf b) (fun b => mapRep_capL hf b) y hyN
  have hq : (C.datum f conj).letterDim (loD C f conj (T.L.strand sh, true)) = T.q := (hdim _ hA).trans (T.dim_strand sh)
  have hy : (C.datum f conj).letterDim (loD C f conj y) = T.old.dim y.1 := (hdim y hyN).trans (T.dim_old hold)
  have bu := SymPlGH.Even.Support.blockUnitary_of_magic (T.magic sh) y hold
  refine ⟨_, pair_mul_of_sum _ (fun o₁ o₂ i₁ i₂ => T.pass sh y o₂ i₁ o₁ i₂) (fun i₁ i₂ o₁ o₂ => T.pass sh y o₂ i₁ i₂ o₁)
    (fun o i => hrep o i) (fun o₁ o₁' o₂ o₂' => ?_)⟩
  have key := bu.right (finCongr hq o₂) (finCongr hq o₂') (finCongr hy o₁) (finCongr hy o₁')
  have lhs := Fintype.sum_equiv (finCongr hq) (fun i₁ => ∑ i₂ : Fin ((C.datum f conj).letterDim (loD C f conj y)),
      T.pass sh y o₂.val i₁.val o₁.val i₂.val * T.pass sh y o₂'.val i₁.val i₂.val o₁'.val)
    (fun f' => ∑ m : Fin (T.old.dim y.1), T.pass sh y (finCongr hq o₂).val f'.val (finCongr hy o₁).val m.val *
      T.pass sh y (finCongr hq o₂').val f'.val m.val (finCongr hy o₁').val)
    (fun i₁ => Fintype.sum_equiv (finCongr hy) _ _ fun _ => rfl)
  refine lhs.trans (key.trans ?_)
  simp only [EmbeddingLike.apply_eq_iff_eq, and_comm]

include hf rotTable hdim hA in
/-- **The passage of the middle rail through the dual of an old letter is invertible** (Theorem 14.1
and Lemma 14.24): its
value has a right inverse by the unitarity of the magic blocks and their self-adjointness. -/
theorem value_rotC_rightInv (y : Letter) (hyN : y.1 ∈ κ.names) (hold : y.1 ∈ T.oldLetters) :
    ∃ g : Matrix (WordIdx (C.datum f conj).letterDim [loD C f conj (dualLetter y), loD C f conj (T.L.strand sh, true)])
        (WordIdx (C.datum f conj).letterDim [loD C f conj (T.L.strand sh, true), loD C f conj (dualLetter y)]) L.K,
      Expr.value (C.datum f conj).letterDim (C.datum f conj).signatureMat
        (rotC C f conj T sh rotIdx rotIn rotOut (dualLetter y)) * g = 1 := by
  have hrep := mapRep_rotC (conj := conj) (rotIn := rotIn) (rotOut := rotOut) hf rotTable (dualLetter y) hyN
  rw [dualLetter_dualLetter] at hrep
  have hq : (C.datum f conj).letterDim (loD C f conj (T.L.strand sh, true)) = T.q := (hdim _ hA).trans (T.dim_strand sh)
  have hy : (C.datum f conj).letterDim (loD C f conj (dualLetter y)) = T.old.dim y.1 :=
    (hdim (dualLetter y) hyN).trans (T.dim_old hold)
  have bu := SymPlGH.Even.Support.blockUnitary_of_magic (T.magic sh) y hold
  have hsa := (T.magic sh).selfAdjoint y hold
  refine ⟨_, pair_mul_of_sum _ (fun o₁ o₂ i₁ i₂ => T.pass sh y o₁ i₂ i₁ o₂) (fun i₁ i₂ o₁ o₂ => T.pass sh y o₁ i₂ o₂ i₁)
    (fun o i => hrep o i) (fun o₁ o₁' o₂ o₂' => ?_)⟩
  have key := bu.right (finCongr hq o₁) (finCongr hq o₁') (finCongr hy o₂) (finCongr hy o₂')
  have hstar : ∀ (i₁ : Fin ((C.datum f conj).letterDim (loD C f conj (dualLetter y))))
      (i₂ : Fin ((C.datum f conj).letterDim (loD C f conj (T.L.strand sh, true)))),
      T.pass sh y o₁.val i₂.val i₁.val o₂.val * T.pass sh y o₁'.val i₂.val o₂'.val i₁.val =
        star (T.pass sh y o₁.val i₂.val o₂.val i₁.val * T.pass sh y o₁'.val i₂.val i₁.val o₂'.val) := by
    intro i₁ i₂
    rw [star_mul', hsa, hsa]
  rw [Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => hstar i₁ i₂]
  simp only [← star_sum]
  rw [Finset.sum_comm]
  have lhs := Fintype.sum_equiv (finCongr hq)
    (fun i₂ => ∑ i₁ : Fin ((C.datum f conj).letterDim (loD C f conj (dualLetter y))),
      T.pass sh y o₁.val i₂.val o₂.val i₁.val * T.pass sh y o₁'.val i₂.val i₁.val o₂'.val)
    (fun f' => ∑ m : Fin (T.old.dim y.1), T.pass sh y (finCongr hq o₁).val f'.val (finCongr hy o₂).val m.val *
      T.pass sh y (finCongr hq o₁').val f'.val m.val (finCongr hy o₂').val)
    (fun i₂ => Fintype.sum_equiv (finCongr hy) _ _ fun _ => rfl)
  rw [lhs, key]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp

include hf rotTable hdim hA in
/-- **The right rail passing the dual of an old letter is invertible** (Theorem 14.1 and
Lemma 14.24): its value, the strand
block of the dual letter at the output `[k, q]` and the input `[p, i]`, has a right inverse by the unitarity of the
magic blocks. -/
theorem value_rightPass_rightInv (y : Letter) (hyN : y.1 ∈ κ.names) (hold : y.1 ∈ T.oldLetters) :
    ∃ g : Matrix (WordIdx (C.datum f conj).letterDim [loD C f conj (dualLetter y), loD C f conj (T.L.strand sh, false)])
        (WordIdx (C.datum f conj).letterDim [loD C f conj (T.L.strand sh, false), loD C f conj (dualLetter y)]) L.K,
      Expr.value (C.datum f conj).letterDim (C.datum f conj).signatureMat (rightPass (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj) y) * g = 1 := by
  have hrep := mapRep_rightPass (lo := loD C f conj) (A := T.L.strand sh)
    (rot := rotC C f conj T sh rotIdx rotIn rotOut) (cup := cupL C f conj) (cap := capL C f conj) (T.pass sh)
    (fun b => C.dim_lo_dualLetter (f := f) (conj := conj) b) (fun x => x ∈ κ.names)
    (fun z hz => mapRep_rotC hf rotTable z hz) (fun b => mapRep_cupL hf b) (fun b => mapRep_capL hf b) y hyN
  have hq : (C.datum f conj).letterDim (loD C f conj (T.L.strand sh, false)) = T.q :=
    (hdim _ hA).trans (T.dim_strand sh)
  have hy : (C.datum f conj).letterDim (loD C f conj (dualLetter y)) = T.old.dim y.1 :=
    (hdim (dualLetter y) hyN).trans (T.dim_old hold)
  have bu := SymPlGH.Even.Support.blockUnitary_of_magic (T.magic sh) (dualLetter y) hold
  refine ⟨_, pair_mul_of_sum _ (fun o₁ o₂ i₁ i₂ => T.pass sh (dualLetter y) i₂ o₁ o₂ i₁)
    (fun i₁ i₂ o₁ o₂ => T.pass sh (dualLetter y) i₂ o₁ i₁ o₂) (fun o i => hrep o i) (fun o₁ o₁' o₂ o₂' => ?_)⟩
  have key := bu.left (finCongr hq o₁) (finCongr hq o₁') (finCongr hy o₂) (finCongr hy o₂')
  rw [Finset.sum_comm]
  have lhs := Fintype.sum_equiv (finCongr hq)
    (fun i₂ => ∑ i₁ : Fin ((C.datum f conj).letterDim (loD C f conj (dualLetter y))),
      T.pass sh (dualLetter y) i₂.val o₁.val o₂.val i₁.val * T.pass sh (dualLetter y) i₂.val o₁'.val i₁.val o₂'.val)
    (fun k => ∑ m : Fin (T.old.dim (dualLetter y).1), T.pass sh (dualLetter y) k.val (finCongr hq o₁).val
      (finCongr hy o₂).val m.val * T.pass sh (dualLetter y) k.val (finCongr hq o₁').val m.val (finCongr hy o₂').val)
    (fun i₂ => Fintype.sum_equiv (finCongr hy) _ _ fun _ => rfl)
  refine lhs.trans (key.trans ?_)
  simp only [EmbeddingLike.apply_eq_iff_eq]

end Passages

section Pieces

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

include hI mate in
/-- **The typed cup of a letter is the cup coupon of its typed letter** (Lemma 13.25). -/
theorem sigma_typedImage_cupL (y : Letter) (ρ : Equiv.Perm V)
    (hu : Expr.Untwisted (routeLifted TD f conj s).σ (cupL C f conj y)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (cupL C f conj y) hu⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, datumCupE (TD.datum f conj) (TD.lo (routeTypedLetter κ.names s y ρ))⟩ := by
  have hcup : ∀ ρ a, I.coupon ρ (datumCup (C.datum f conj) (C.lo a)) =
      datumCup (TD.datum f conj) (TD.lo (routeTypedLetter κ.names s a ρ)) := fun ρ a => by
    rw [hI]
    exact routeTypedCoupon_cup_lo hTC mate ρ a
  refine (typedImage_letterCup (R₀ := C.datum f conj) (R := TD.datum f conj) (T := routeLifted TD f conj s)
    (lo := C.lo) (lo' := TD.lo) (tl := routeTypedLetter κ.names s) I (C.lo_dual_datum (f := f) (conj := conj))
    (TD.lo_dual_datum (f := f) (conj := conj)) hcup y ρ hu).trans ?_
  exact ((sigma_castTarget _ _).trans (sigma_castSource _ _)).trans
    ((sigma_castTarget _ _).trans (sigma_castSource _ _)).symm

include hI mate in
/-- **The typed cap of a letter is the cap coupon of its typed letter** at the lift before the letter (Lemma 13.25). -/
theorem sigma_typedImage_capL (y : Letter) (ρ : Equiv.Perm V)
    (hu : Expr.Untwisted (routeLifted TD f conj s).σ (capL C f conj y)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (capL C f conj y) hu⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, datumCapE (TD.datum f conj) (TD.lo (routeTypedLetter κ.names s y
        (((routeLifted TD f conj s).σ (C.lo y))⁻¹ * ρ)))⟩ := by
  have hcap : ∀ ρ a, I.coupon ρ (datumCap (C.datum f conj) (C.lo a)) = datumCap (TD.datum f conj)
      (TD.lo (routeTypedLetter κ.names s a (((routeLifted TD f conj s).σ (C.lo a))⁻¹ * ρ))) := fun ρ a => by
    rw [hI]
    exact routeTypedCoupon_cap_lo hTC mate ρ a
  refine (typedImage_letterCap (R₀ := C.datum f conj) (R := TD.datum f conj) (T := routeLifted TD f conj s)
    (lo := C.lo) (lo' := TD.lo) (tl := routeTypedLetter κ.names s) I (C.lo_dual_datum (f := f) (conj := conj))
    (TD.lo_dual_datum (f := f) (conj := conj)) hcap y ρ hu).trans ?_
  exact ((sigma_castTarget _ _).trans (sigma_castSource _ _)).trans
    ((sigma_castTarget _ _).trans (sigma_castSource _ _)).symm

include hI mate in
/-- **The typed cup of a dual letter, retyped, is the cup coupon of its typed letter.** -/
theorem sigma_typedImage_cupDual (y : Letter) (ρ : Equiv.Perm V)
    (hu : Expr.Untwisted (routeLifted TD f conj s).σ (cupDual (loD C f conj) (cupL C f conj) y)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (cupDual (loD C f conj) (cupL C f conj) y) hu⟩ :
        Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, datumCupE (TD.datum f conj) (TD.lo (routeTypedLetter κ.names s (dualLetter y) ρ))⟩ := by
  unfold cupDual
  exact (sigma_typedImage_castTarget I ρ _ _ hu ((untwisted_castTarget _ _).mp hu)).trans
    (sigma_typedImage_cupL hI mate (dualLetter y) ρ _)

include hI mate in
/-- **The typed cap of a dual letter, retyped, is the cap coupon of its typed letter.** -/
theorem sigma_typedImage_capDual (y : Letter) (ρ : Equiv.Perm V)
    (hu : Expr.Untwisted (routeLifted TD f conj s).σ (capDual (loD C f conj) (capL C f conj) y)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (capDual (loD C f conj) (capL C f conj) y) hu⟩ :
        Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, datumCapE (TD.datum f conj) (TD.lo (routeTypedLetter κ.names s (dualLetter y)
        (((routeLifted TD f conj s).σ (C.lo (dualLetter y)))⁻¹ * ρ)))⟩ := by
  unfold capDual
  exact (sigma_typedImage_castSource I ρ _ _ hu ((untwisted_castSource _ _).mp hu)).trans
    (sigma_typedImage_capL hI mate (dualLetter y) ρ _)

variable {T : ReplayTable L.K} (sh : Bool) (rotIdx : Letter → Fin C.coupons)
  (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hA : (T.L.strand sh, true).1 ∈ κ.names) (hrail : s (T.L.strand sh, true) = 1)

include hI in
/-- **The typed passage of a rail is the typed coupon of the passage on the typed words** (Lemma 13.25). -/
theorem sigma_typedImage_rotC (z : Letter) (ρ : Equiv.Perm V)
    (hu : Expr.Untwisted (routeLifted TD f conj s).σ (rotC C f conj T sh rotIdx rotIn rotOut z)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (rotC C f conj T sh rotIdx rotIn rotOut z) hu⟩ :
        Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, castTarget (railSwap_output hTC hA hrail rotIn rotOut z ρ) (castSource
        (railSwap_input hTC hA hrail rotIn rotOut z ρ) (SymPlGH.Evaluation.Odd.Record.Expr.coupon
          (TD.tableCoupon f conj (hTC.num (.inl (rotIdx z, ρ))))))⟩ := by
  obtain ⟨hin, hout, he⟩ := typedImage_castCoupon I ρ (C.tableCoupon f conj (rotIdx z))
    (rotC_input C f conj T sh rotIdx rotIn z) (rotC_output C f conj T sh rotIdx rotOut z) rfl hu
    (TD.tableCoupon f conj (hTC.num (.inl (rotIdx z, ρ)))) (by rw [hI]; exact routeTypedCoupon_table hTC ρ (rotIdx z))
  exact (congrArg (fun x => (⟨_, _, x⟩ : Σ u v, OExpr (TD.datum f conj).signature u v)) he).trans
    ((sigma_bendCastExpr _ _ _).trans ((sigma_castTarget _ _).trans (sigma_castSource _ _)).symm)

end Pieces

section Words

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- The input word of the gate of a letter on the leg of a shore: `[Aᵛ, Aᵛ, A]`. -/
abbrev gateInW [StarRing L.K] (T : ReplayTable L.K) (sh : Bool) : List (Fin (C.datum f conj).letters) :=
  [loD C f conj (T.L.strand sh, true), loD C f conj (T.L.strand sh, true), loD C f conj (T.L.strand sh, false)]

/-- The output word of the gate of a letter on the leg of a shore: `[y, Aᵛ, Aᵛ, A, yᵛ]`. -/
abbrev gateOutW [StarRing L.K] (T : ReplayTable L.K) (sh : Bool) (y : Letter) : List (Fin (C.datum f conj).letters) :=
  [loD C f conj y, loD C f conj (T.L.strand sh, true), loD C f conj (T.L.strand sh, true),
    loD C f conj (T.L.strand sh, false), loD C f conj (dualLetter y)]

end Words

section StripGate

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {nodup : κ.names.Nodup} {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters}

/-- **The strip gate at the leg port of a shore is the gate of the letter of its far letter** (Lemma 14.37), with its
words. -/
theorem sigma_stripGate_legW (hne : legW C f conj T false ≠ legW C f conj T true) (sh : Bool)
    (a : Fin (C.datum f conj).letters) :
    (⟨_, _, stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a (legW C f conj T sh)⟩ :
        Σ u v, OExpr (C.datum f conj).signature u v) =
      ⟨_, _, gateY (loD C f conj) (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
        (cupL C f conj) (capL C f conj) (gateLetter C f conj line ℓ₀ a)⟩ := by
  cases sh
  · unfold stripGate
    rw [dite_eq_left rfl]
    exact (sigma_castSource _ _).trans ((sigma_castTarget _ _).trans
      ((sigma_castSource _ _).trans (sigma_castTarget _ _)))
  · unfold stripGate
    rw [dite_eq_right (fun h => hne h.symm), dite_eq_left rfl]
    exact (sigma_castSource _ _).trans ((sigma_castTarget _ _).trans
      ((sigma_castSource _ _).trans (sigma_castTarget _ _)))

end StripGate

section Facts

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)) (laws : (TD.datum f conj).Laws)

include hI mate hfT hc in
/-- The typed cup of a letter reads one slot at its two legs (Section 14). -/
theorem outEqProp_typedCupL (y : Letter) (n : ℕ) :
    ∀ κ hu, OutEqProp (TD.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (LiftedLetters.typedImage I κ (cupL C f conj y) hu) :=
  fun κ hu => transfer_sigma (OutEqProp (TD.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]))
    (sigma_typedImage_cupL hI mate y κ hu).symm (outEqProp_datumCupE TD hfT hc laws _ n)

include hI mate hfT hc in
/-- The typed cap of a letter reads one slot at its two legs (Section 14). -/
theorem inEqProp_typedCapL (y : Letter) (n : ℕ) :
    ∀ κ hu, InEqProp (TD.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (LiftedLetters.typedImage I κ (capL C f conj y) hu) :=
  fun κ hu => transfer_sigma (InEqProp (TD.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]))
    (sigma_typedImage_capL hI mate y κ hu).symm (inEqProp_datumCapE TD hfT hc laws _ n)

include hI mate hfT hc in
/-- The typed cup of a dual letter reads one slot at its two legs (Section 14). -/
theorem outEqProp_typedCupDual (y : Letter) (n : ℕ) :
    ∀ κ hu, OutEqProp (TD.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (LiftedLetters.typedImage I κ (cupDual (loD C f conj) (cupL C f conj) y) hu) :=
  fun κ hu => transfer_sigma (OutEqProp (TD.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]))
    (sigma_typedImage_cupDual hI mate y κ hu).symm (outEqProp_datumCupE TD hfT hc laws _ n)

include hI mate hfT hc in
/-- The typed cap of a dual letter reads one slot at its two legs (Section 14). -/
theorem inEqProp_typedCapDual (y : Letter) (n : ℕ) :
    ∀ κ hu, InEqProp (TD.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (LiftedLetters.typedImage I κ (capDual (loD C f conj) (capL C f conj) y) hu) :=
  fun κ hu => transfer_sigma (InEqProp (TD.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]))
    (sigma_typedImage_capDual hI mate y κ hu).symm (inEqProp_datumCapE TD hfT hc laws _ n)

include hI mate hfT hc in
/-- The typed readers of a letter and its dual at different slots kill the typed cup (Section 14). -/
theorem killProp_typedCupL (y : Letter) (i j : ℕ) (hij : i ≠ j) :
    ∀ κ hu, KillProp (TD.datum f conj) laws (optPos [some i, some j]) _ _
      (LiftedLetters.typedImage I κ (cupL C f conj y) hu) :=
  fun κ hu => transfer_sigma (KillProp (TD.datum f conj) laws (optPos [some i, some j]))
    (sigma_typedImage_cupL hI mate y κ hu).symm (killProp_datumCupE TD hfT hc laws _ i j hij)

include hI mate hfT hc in
/-- The typed readers of a line letter and its dual at one slot factor through the typed cup
(Lemmas 13.23 and 14.32). -/
theorem factorProp_typedCupL {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ c, 0 < M.size c}
    (ML : MultLines M hsize) (y : Letter) (n : ℕ)
    (hline : ∀ ρ, M.isLine (TD.lo (routeTypedLetter κ.names s y ρ)))
    (hline' : ∀ ρ, M.isLine ((TD.datum f conj).dual (TD.lo (routeTypedLetter κ.names s y ρ))))
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin ((TD.datum f conj).readerCount b)) c, ∃ c', 0 < M.mult b i c c') :
    ∀ κ hu, FactorProp (TD.datum f conj) laws (optPos [some n, some n]) _ _
      (LiftedLetters.typedImage I κ (cupL C f conj y) hu) :=
  fun κ hu => transfer_sigma (FactorProp (TD.datum f conj) laws (optPos [some n, some n]))
    (sigma_typedImage_cupL hI mate y κ hu).symm
    (factorProp_datumCupE TD hfT hc laws ML _ (hline κ) (hline' κ) (hrow _ (hline κ)) n)

variable {T : ReplayTable L.K} (sh : Bool) (rotIdx : Letter → Fin C.coupons)
  (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hA : T.L.strand sh ∈ κ.names) (hrail : s (T.L.strand sh, true) = 1)

include hI hfT hc hA hrail in
/-- **The typed passage of a rail carries the reader of the passed letter** (Lemma 14.24), at every slot, from the code
form of its reader square and the gate data of its naturality. -/
theorem squareProp_typedRotC
    (data : ∀ z ρ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
      (typedLetter s (T.L.strand sh, true) ρ) (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))
      (C.couponTable (rotIdx z)))
    (hcode : ∀ z ρ, TD.LetterCode (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)))
      (TD.lo (typedLetter s (T.L.strand sh, true) ρ))
      (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ)))
      ((railSwapMatrix TD C s rotIdx (T.L.strand sh, true) z ρ).map L.complexEmbedding)) :
    ∀ z k κ hu, SquareProp (TD.datum f conj) laws (optPos [some k, none]) (optPos [none, some k]) _ _
      (LiftedLetters.typedImage I κ (rotC C f conj T sh rotIdx rotIn rotOut z) hu) :=
  fun z k κ hu => transfer_sigma (SquareProp (TD.datum f conj) laws (optPos [some k, none]) (optPos [none, some k]))
    (sigma_typedImage_rotC hI sh rotIdx rotIn rotOut hA hrail z κ hu).symm
    (squareProp_castCoupon_swap laws _ (railSwap_input hTC hA hrail rotIn rotOut z κ)
      (railSwap_output hTC hA hrail rotIn rotOut z κ) (railSwapMatrix TD C s rotIdx (T.L.strand sh, true) z κ)
      (heq_signatureMat_railSwap hTC hA hrail rotIn rotOut hfT z κ)
      (passesReference_railSwap hTC hA hrail rotIn rotOut hfT z κ
        (codeNatural_routeRail hTC hA hrail rotIn rotOut z κ (data z κ)))
      (letterSquare_railSwap hfT hc z κ (hcode z κ)) k)

variable (data : ∀ z ρ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
      (typedLetter s (T.L.strand sh, true) ρ) (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))
      (C.couponTable (rotIdx z)))
  (hcode : ∀ z ρ, TD.LetterCode (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)))
      (TD.lo (typedLetter s (T.L.strand sh, true) ρ))
      (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ)))
      ((railSwapMatrix TD C s rotIdx (T.L.strand sh, true) z ρ).map L.complexEmbedding))
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (rotTable : ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx z) o i = rotRailEntry T sh z o i)
  (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)

include hI mate hfT hc hA hrail data hcode hf rotTable hdim in
/-- **The gate covers the readers at the typed gate of a letter on the leg of a shore** (Lemma 14.32): at a right lift
`l`, the summed readers of the selected words of the output, with the letter at `sf` and its dual at `sd = sf`, factor
through the typed gate, when the gate is forced, the letter is an old letter whose typed letters and their duals are
lines meeting every block on the left. -/
theorem typedLegGate_selOn_range {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ c, 0 < M.size c}
    (ML : MultLines M hsize) (y : Letter) (hyN : y.1 ∈ κ.names) (hold : y.1 ∈ T.oldLetters)
    (hline : ∀ ρ, M.isLine (TD.lo (routeTypedLetter κ.names s y ρ)))
    (hline' : ∀ ρ, M.isLine ((TD.datum f conj).dual (TD.lo (routeTypedLetter κ.names s y ρ))))
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin ((TD.datum f conj).readerCount b)) c, ∃ c', 0 < M.mult b i c c')
    (l : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ (gateY (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj) y))
    (hF : Forced (TD.datum f conj) laws (LiftedLetters.typedImage I l (gateY (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj) y) h))
    {yT y'T : Fin (TD.datum f conj).letters} (hy : (routeLifted TD f conj s).lo l (loD C f conj y) = yT)
    (hy' : (routeLifted TD f conj s).lo ((routeLifted TD f conj s).σ (loD C f conj y) * l)
      (loD C f conj (dualLetter y)) = y'T)
    (sf : Fin ((TD.datum f conj).readerCount yT)) (sd : Fin ((TD.datum f conj).readerCount y'T))
    (hsd : sd.val = sf.val)
    (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount (LiftedLetters.typedImage I l
      (gateY (loD C f conj) (T.L.strand sh) (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj)
        y) h))
    (hcn : (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I l (gateY (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj) y) h) ℓ) :
    ∃ Z : Matrix ((TD.datum f conj).Reg × WordIdx (TD.datum f conj).letterDim
          ((routeLifted TD f conj s).word (gateInW C f conj T sh)
          (leftLift (routeLifted TD f conj s).σ (gateInW C f conj T sh) l)))
        ((TD.datum f conj).Reg × WordIdx (TD.datum f conj).letterDim
          ((routeLifted TD f conj s).word (gateOutW C f conj T sh y)
          (leftLift (routeLifted TD f conj s).σ (gateOutW C f conj T sh y) l))) L.K,
      (TD.datum f conj).selOn laws ((routeLifted TD f conj s).word (gateOutW C f conj T sh y)
          (leftLift (routeLifted TD f conj s).σ (gateOutW C f conj T sh y) l))
          (EndSelP yT y'T sf sd ((routeLifted TD f conj s).word (gateOutW C f conj T sh y)
          (leftLift (routeLifted TD f conj s).σ (gateOutW C f conj T sh y) l))) *
        ((TD.datum f conj).unitOf laws (LiftedLetters.typedImage I l (gateY (loD C f conj) (T.L.strand sh)
          (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj) y) h) ℓ * Z) =
      (TD.datum f conj).selOn laws ((routeLifted TD f conj s).word (gateOutW C f conj T sh y)
          (leftLift (routeLifted TD f conj s).σ (gateOutW C f conj T sh y) l))
          (EndSelP yT y'T sf sd ((routeLifted TD f conj s).word (gateOutW C f conj T sh y)
          (leftLift (routeLifted TD f conj s).σ (gateOutW C f conj T sh y) l))) := by
  have hσA : (routeLifted TD f conj s).σ (loD C f conj (T.L.strand sh, true)) = 1 :=
    (routeLifted_σ_lo (a := (T.L.strand sh, true)) hA).trans hrail
  have hσA2 : (routeLifted TD f conj s).σ (loD C f conj (T.L.strand sh, false)) = 1 :=
    (routeLifted_σ_lo (a := (T.L.strand sh, false)) hA).trans (by rw [show ((T.L.strand sh, false) : Letter) =
      ((T.L.strand sh, true).1, !(T.L.strand sh, true).2) from rfl, mate, hrail, inv_one])
  refine typedImage_gateY_selOn_range I laws (loD C f conj) (T.L.strand sh) (rotC C f conj T sh rotIdx rotIn rotOut)
    (cupL C f conj) (capL C f conj) y l hσA hσA2 (routeLifted_σ_loD_dual mate y) h h.2.1 h.1.2.1.1.1 h.1.2.1.2.2
    h.2.2.2 hF hy hy' sf sd (outEqProp_typedCupL hI mate hfT hc laws y sf.val)
    (inEqProp_typedCapL hI mate hfT hc laws y sf.val) (outEqProp_typedCupDual hI mate hfT hc laws y sd.val)
    (inEqProp_typedCapDual hI mate hfT hc laws y sd.val)
    (squareProp_typedRotC hI hfT hc laws sh rotIdx rotIn rotOut hA hrail data hcode) ?_ ?_ ?_ ?_ ℓ hcn
  · rw [hsd]
    exact factorProp_typedCupL hI mate hfT hc laws ML y sf.val hline hline' hrow
  · intro κ hu hFκ
    obtain ⟨g, hg⟩ := value_leftPass_rightInv (rotIn := rotIn) (rotOut := rotOut) hf rotTable hdim hA y hyN hold
    exact rightInvProp_of_value laws _ hFκ _ (value_typedImage_rightInv I κ _ hu g hg)
  · intro κ hu hFκ
    obtain ⟨g, hg⟩ := value_rotC_rightInv (rotIn := rotIn) (rotOut := rotOut) hf rotTable hdim hA y hyN hold
    exact rightInvProp_of_value laws _ hFκ _ (value_typedImage_rightInv I κ _ hu g hg)
  · intro κ hu hFκ
    obtain ⟨g, hg⟩ := value_rightPass_rightInv (rotIn := rotIn) (rotOut := rotOut) hf rotTable hdim hA y hyN hold
    exact rightInvProp_of_value laws _ hFκ _ (value_typedImage_rightInv I κ _ hu g hg)

include hI mate hfT hc hA hrail data hcode in
/-- **The typed gate of a letter on the leg of a shore kills the summed readers at different slots**
(Lemmas 14.23 and 14.32). -/
theorem typedLegGate_selOn_kill (y : Letter)
    (l : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ (gateY (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj) y))
    (hF : Forced (TD.datum f conj) laws (LiftedLetters.typedImage I l (gateY (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj) y) h))
    {yT y'T : Fin (TD.datum f conj).letters} (hy : (routeLifted TD f conj s).lo l (loD C f conj y) = yT)
    (hy' : (routeLifted TD f conj s).lo ((routeLifted TD f conj s).σ (loD C f conj y) * l)
      (loD C f conj (dualLetter y)) = y'T)
    (sf : Fin ((TD.datum f conj).readerCount yT)) (sd : Fin ((TD.datum f conj).readerCount y'T))
    (hsd : sd.val ≠ sf.val)
    (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount (LiftedLetters.typedImage I l
      (gateY (loD C f conj) (T.L.strand sh) (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj)
        y) h))
    (hcn : (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I l (gateY (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj) y) h) ℓ) :
    (TD.datum f conj).selOn laws ((routeLifted TD f conj s).word (gateOutW C f conj T sh y)
          (leftLift (routeLifted TD f conj s).σ (gateOutW C f conj T sh y) l))
          (EndSelP yT y'T sf sd ((routeLifted TD f conj s).word (gateOutW C f conj T sh y)
          (leftLift (routeLifted TD f conj s).σ (gateOutW C f conj T sh y) l))) *
      (TD.datum f conj).unitOf laws (LiftedLetters.typedImage I l (gateY (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj) y) h) ℓ = 0 := by
  have hσA : (routeLifted TD f conj s).σ (loD C f conj (T.L.strand sh, true)) = 1 :=
    (routeLifted_σ_lo (a := (T.L.strand sh, true)) hA).trans hrail
  have hσA2 : (routeLifted TD f conj s).σ (loD C f conj (T.L.strand sh, false)) = 1 :=
    (routeLifted_σ_lo (a := (T.L.strand sh, false)) hA).trans (by rw [show ((T.L.strand sh, false) : Letter) =
      ((T.L.strand sh, true).1, !(T.L.strand sh, true).2) from rfl, mate, hrail, inv_one])
  exact typedImage_gateY_selOn_kill I laws (loD C f conj) (T.L.strand sh) (rotC C f conj T sh rotIdx rotIn rotOut)
    (cupL C f conj) (capL C f conj) y l hσA hσA2 (routeLifted_σ_loD_dual mate y) h h.2.1 h.1.2.1.1.1 h.1.2.1.2.2
    h.2.2.2 hF hy hy' sf sd (outEqProp_typedCupL hI mate hfT hc laws y sf.val)
    (inEqProp_typedCapL hI mate hfT hc laws y sf.val) (outEqProp_typedCupDual hI mate hfT hc laws y sd.val)
    (inEqProp_typedCapDual hI mate hfT hc laws y sd.val)
    (squareProp_typedRotC hI hfT hc laws sh rotIdx rotIn rotOut hA hrail data hcode)
    (killProp_typedCupL hI mate hfT hc laws y sf.val sd.val (Ne.symm hsd)) ℓ hcn

end Facts

section Island

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)) (hB1 : B 1 = 1)
  {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀' : Fin (C.datum f conj).letters}
  (hgate : ∀ a Q, (⟨_, _, D.gate a Q⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
    ⟨_, _, stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀' a Q⟩)
  (hne : legW C f conj T false ≠ legW C f conj T true)
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrail : ∀ sh, s (T.L.strand sh, true) = 1)
  (data : ∀ sh z ρ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
    (typedLetter s (T.L.strand sh, true) ρ) (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))
    (C.couponTable (rotIdx sh z)))
  (hcode : ∀ sh z ρ, TD.LetterCode (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)))
    (TD.lo (typedLetter s (T.L.strand sh, true) ρ))
    (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ)))
    ((railSwapMatrix TD C s (rotIdx sh) (T.L.strand sh, true) z ρ).map L.complexEmbedding))
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (rotTable : ∀ sh, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx sh z) o i = rotRailEntry T sh z o i)
  (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)

include hgate hne in
/-- **The typed strip gate at a matched pair is the typed gate of the letter on the leg of the shore**, with its
words. -/
theorem sigma_tdGate_legW (sh : Bool) {a : Fin (C.datum f conj).letters} (hP : D.leg (legW C f conj T sh))
    (ha : D.good a) (l : Equiv.Perm V) :
    ∃ hU : Expr.Untwisted (routeLifted TD f conj s).σ (gateY (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupL C f conj) (capL C f conj)
        (gateLetter C f conj line ℓ₀' a)),
      (⟨_, _, D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l)⟩ :
          Σ u v, OExpr (TD.datum f conj).signature u v) =
        ⟨_, _, LiftedLetters.typedImage I l (gateY (loD C f conj) (T.L.strand sh)
          (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupL C f conj) (capL C f conj)
          (gateLetter C f conj line ℓ₀' a)) hU⟩ := by
  have hU := D.gateLaws.untwisted a (legW C f conj T sh)
  have hU1 : Expr.Untwisted (routeLifted TD f conj s).σ
      (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀' a (legW C f conj T sh)) :=
    transfer_sigma (fun _ _ e => Expr.Untwisted (routeLifted TD f conj s).σ e) (hgate a _) hU
  have hU2 := transfer_sigma (fun _ _ e => Expr.Untwisted (routeLifted TD f conj s).σ e)
    (sigma_stripGate_legW hne sh a) hU1
  have h0 := D.gateLaws.sigma_typedGate_matched (ℓ₀T := D.ℓ₀) I hP ha l
  have h1 := sigma_typedImage_congr I l (hgate a _) hU hU1
  have h2 := sigma_typedImage_congr I l (sigma_stripGate_legW hne sh a) hU1 hU2
  exact ⟨hU2, h0.trans (h1.trans h2)⟩

include hI mate hgate hne in
/-- The output word of the typed strip gate at a matched pair: the far letter and the dual letter at their lifts, the
rails between. -/
theorem tdGate_letters (sh : Bool) {a : Fin (C.datum f conj).letters} (hP : D.leg (legW C f conj T sh))
    (ha : D.good a) (l : Equiv.Perm V) (hA' : T.L.strand sh ∈ κ.names) (hrail' : s (T.L.strand sh, true) = 1) :
    (routeLifted TD f conj s).lo l (loD C f conj (gateLetter C f conj line ℓ₀' a)) =
        D.tdFar ((routeLifted TD f conj s).lo l a) ∧
      (routeLifted TD f conj s).lo ((routeLifted TD f conj s).σ (loD C f conj (gateLetter C f conj line ℓ₀' a)) * l)
        (loD C f conj (dualLetter (gateLetter C f conj line ℓ₀' a))) = D.tdDual ((routeLifted TD f conj s).lo l a) := by
  obtain ⟨hU, hSig⟩ := D.sigma_tdGate_legW (I := I) hgate hne sh hP ha l
  have hσA : (routeLifted TD f conj s).σ (loD C f conj (T.L.strand sh, true)) = 1 :=
    (routeLifted_σ_lo (a := (T.L.strand sh, true)) hA').trans hrail'
  have hσA2 : (routeLifted TD f conj s).σ (loD C f conj (T.L.strand sh, false)) = 1 :=
    (routeLifted_σ_lo (a := (T.L.strand sh, false)) hA').trans (by rw [show ((T.L.strand sh, false) : Letter) =
      ((T.L.strand sh, true).1, !(T.L.strand sh, true).2) from rfl, mate, hrail', inv_one])
  have hσm := routeLifted_σ_loD_dual (TD := TD) (C := C) (f := f) (conj := conj) mate
    (gateLetter C f conj line ℓ₀' a)
  have hw : [D.tdFar ((routeLifted TD f conj s).lo l a)] ++ (D.tdNext ((routeLifted TD f conj s).lo l a)
      ((routeLifted TD f conj s).word (legW C f conj T sh) l) ++ [D.tdDual ((routeLifted TD f conj s).lo l a)]) =
      (routeLifted TD f conj s).word (gateOutW C f conj T sh (gateLetter C f conj line ℓ₀' a))
        (leftLift (routeLifted TD f conj s).σ (gateOutW C f conj T sh (gateLetter C f conj line ℓ₀' a)) l) :=
    congrArg (fun (x : Σ u v, OExpr (TD.datum f conj).signature u v) => x.2.1) hSig
  have hlift : leftLift (routeLifted TD f conj s).σ (gateOutW C f conj T sh (gateLetter C f conj line ℓ₀' a)) l =
      l := by
    show (1 * (routeLifted TD f conj s).σ (loD C f conj (dualLetter (gateLetter C f conj line ℓ₀' a))) *
      (routeLifted TD f conj s).σ (loD C f conj (T.L.strand sh, false)) *
      (routeLifted TD f conj s).σ (loD C f conj (T.L.strand sh, true)) *
      (routeLifted TD f conj s).σ (loD C f conj (T.L.strand sh, true)) *
      (routeLifted TD f conj s).σ (loD C f conj (gateLetter C f conj line ℓ₀' a)))⁻¹ * l = l
    rw [hσA, hσA2, hσm]
    simp
  rw [hlift] at hw
  have h1 := congrArg List.head? hw
  have h2 := congrArg (fun L => L.reverse.head?) hw
  simp [LiftedLetters.word] at h1
  simp [LiftedLetters.word, hσA, hσA2] at h2
  exact ⟨h1.symm, h2.symm⟩

include hI mate hfT hc hB1 hgate hne hA hrail data hcode hf rotTable hdim in
/-- **The gate covers the readers at the typed strip gate of a matched pair** (Lemma 14.32): at the letter `a' = lo l a`
and the port `Q' = word (legW sh) l`, the summed readers of the selected words of the output of the typed strip gate,
with the far letter at the slot `sf` and the dual letter at the slot `sd = sf`, factor through the gate; the hypothesis
`hZ` of `MultLines.compP_eq_zero_of_endRange` at the typed strip gate. The letter of the pair is an old letter whose
typed letters and their duals are lines meeting every block on the left. -/
theorem tdGate_selOn_range {hsize : ∀ c, 0 < M.size c} (ML : MultLines M hsize)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin ((TD.datum f conj).readerCount b)) c, ∃ c', 0 < M.mult b i c c')
    (sh : Bool) {a : Fin (C.datum f conj).letters} (hP : D.leg (legW C f conj T sh)) (ha : D.good a)
    (hyOld : (gateLetter C f conj line ℓ₀' a).1 ∈ T.oldLetters)
    (hline : ∀ ρ, M.isLine (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ)))
    (hline' : ∀ ρ, M.isLine ((TD.datum f conj).dual
      (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ))))
    (l : Equiv.Perm V) {a' : Fin (TD.datum f conj).letters} {Q' : List (Fin (TD.datum f conj).letters)}
    (ha' : (routeLifted TD f conj s).lo l a = a') (hQ' : (routeLifted TD f conj s).word (legW C f conj T sh) l = Q')
    (sf : Fin ((TD.datum f conj).readerCount (D.tdFar a'))) (sd : Fin ((TD.datum f conj).readerCount (D.tdDual a')))
    (hsd : sd.val = sf.val) (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount (D.tdGate I a' Q'))
    (hcn : (TD.datum f conj).ConsistentNode laws (D.tdGate I a' Q') ℓ) :
    ∃ Z : Matrix ((TD.datum f conj).Reg × WordIdx (TD.datum f conj).letterDim Q')
        ((TD.datum f conj).Reg × WordIdx (TD.datum f conj).letterDim
          ([D.tdFar a'] ++ (D.tdNext a' Q' ++ [D.tdDual a']))) L.K,
      (TD.datum f conj).selOn laws ([D.tdFar a'] ++ (D.tdNext a' Q' ++ [D.tdDual a']))
          (EndSelP (D.tdFar a') (D.tdDual a') sf sd ([D.tdFar a'] ++ (D.tdNext a' Q' ++ [D.tdDual a']))) *
          ((TD.datum f conj).unitOf laws (D.tdGate I a' Q') ℓ * Z) =
        (TD.datum f conj).selOn laws ([D.tdFar a'] ++ (D.tdNext a' Q' ++ [D.tdDual a']))
          (EndSelP (D.tdFar a') (D.tdDual a') sf sd ([D.tdFar a'] ++ (D.tdNext a' Q' ++ [D.tdDual a']))) := by
  subst ha' hQ'
  obtain ⟨hU, hSig⟩ := D.sigma_tdGate_legW (I := I) hgate hne sh hP ha l
  have hF : Forced (TD.datum f conj) laws (LiftedLetters.typedImage I l (gateY (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupL C f conj) (capL C f conj)
      (gateLetter C f conj line ℓ₀' a)) hU) :=
    transfer_sigma (fun _ _ e => Forced (TD.datum f conj) laws e) hSig (D.forced_tdGate I hB1 _ _)
  obtain ⟨hy, hy'⟩ := D.tdGate_letters hI mate hgate hne sh hP ha l (hA sh) (hrail sh)
  have key := fun ℓ' hcn' => typedLegGate_selOn_range hI mate hfT hc laws sh (rotIdx sh) (rotIn sh) (rotOut sh)
    (hA sh) (hrail sh) (data sh) (hcode sh) hf (rotTable sh) hdim ML (gateLetter C f conj line ℓ₀' a)
    (RouteCoupons.nameLetterOf_mem _) hyOld hline hline' hrow l hU hF hy hy' sf sd hsd ℓ' hcn'
  exact transfer_sigma (fun u v e => ∀ ℓ, (TD.datum f conj).ConsistentNode laws e ℓ →
    ∃ Z : Matrix ((TD.datum f conj).Reg × WordIdx (TD.datum f conj).letterDim u)
        ((TD.datum f conj).Reg × WordIdx (TD.datum f conj).letterDim v) L.K,
      (TD.datum f conj).selOn laws v (EndSelP (D.tdFar ((routeLifted TD f conj s).lo l a))
          (D.tdDual ((routeLifted TD f conj s).lo l a)) sf sd v) * ((TD.datum f conj).unitOf laws e ℓ * Z) =
        (TD.datum f conj).selOn laws v (EndSelP (D.tdFar ((routeLifted TD f conj s).lo l a))
          (D.tdDual ((routeLifted TD f conj s).lo l a)) sf sd v))
    hSig.symm key ℓ hcn

include hI mate hfT hc hB1 hgate hne hA hrail data hcode in
/-- **The typed strip gate of a matched pair kills the summed readers at different slots** (Lemmas 14.23 and 14.32): the
vanishing of `MultLines.compProgram_eq_zero_of_kill` at the typed strip gate. -/
theorem tdGate_selOn_kill (sh : Bool) {a : Fin (C.datum f conj).letters} (hP : D.leg (legW C f conj T sh))
    (ha : D.good a) (l : Equiv.Perm V) {a' : Fin (TD.datum f conj).letters}
    {Q' : List (Fin (TD.datum f conj).letters)} (ha' : (routeLifted TD f conj s).lo l a = a')
    (hQ' : (routeLifted TD f conj s).word (legW C f conj T sh) l = Q')
    (sf : Fin ((TD.datum f conj).readerCount (D.tdFar a'))) (sd : Fin ((TD.datum f conj).readerCount (D.tdDual a')))
    (hsd : sd.val ≠ sf.val) (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount (D.tdGate I a' Q'))
    (hcn : (TD.datum f conj).ConsistentNode laws (D.tdGate I a' Q') ℓ) :
    (TD.datum f conj).selOn laws ([D.tdFar a'] ++ (D.tdNext a' Q' ++ [D.tdDual a']))
        (EndSelP (D.tdFar a') (D.tdDual a') sf sd ([D.tdFar a'] ++ (D.tdNext a' Q' ++ [D.tdDual a']))) *
      (TD.datum f conj).unitOf laws (D.tdGate I a' Q') ℓ = 0 := by
  subst ha' hQ'
  obtain ⟨hU, hSig⟩ := D.sigma_tdGate_legW (I := I) hgate hne sh hP ha l
  have hF : Forced (TD.datum f conj) laws (LiftedLetters.typedImage I l (gateY (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupL C f conj) (capL C f conj)
      (gateLetter C f conj line ℓ₀' a)) hU) :=
    transfer_sigma (fun _ _ e => Forced (TD.datum f conj) laws e) hSig (D.forced_tdGate I hB1 _ _)
  obtain ⟨hy, hy'⟩ := D.tdGate_letters hI mate hgate hne sh hP ha l (hA sh) (hrail sh)
  have key := fun ℓ' hcn' => typedLegGate_selOn_kill hI mate hfT hc laws sh (rotIdx sh) (rotIn sh) (rotOut sh)
    (hA sh) (hrail sh) (data sh) (hcode sh) (gateLetter C f conj line ℓ₀' a) l hU hF hy hy' sf sd hsd ℓ' hcn'
  exact transfer_sigma (fun u v e => ∀ ℓ, (TD.datum f conj).ConsistentNode laws e ℓ →
    (TD.datum f conj).selOn laws v (EndSelP (D.tdFar ((routeLifted TD f conj s).lo l a))
      (D.tdDual ((routeLifted TD f conj s).lo l a)) sf sd v) * (TD.datum f conj).unitOf laws e ℓ = 0)
    hSig.symm key ℓ hcn

end RouteIslandC

end Island

end SymPlGH.Record.Direct
