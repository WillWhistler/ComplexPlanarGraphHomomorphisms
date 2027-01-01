module

public import SymPlGH.Evaluation.Odd.Record.NeutralLetterBend
public import SymPlGH.Evaluation.Odd.Record.WordAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The standard bend of a neutral letter and the closure of the last letter at a member

Lemma 15.17 (positive traces of actual projections on neutral objects are one scalar at every simple block of
`R` under `h`; there the positive relative bends are standard and the contractions are ordinary positive traces),
Lemma 15.24 (the dimension of a neutral object of verifying dimension `l` over `e` is `l dim(e R)`).

At a member `C` of the phase calculation, for a live piece `a` with neutral word `w = w_a`, projection `Q = 1_a` and
positive cup `η = Δ_a η_a` read on `w w` (`letterCup`):

* `NMor.adj_coev`, `NMor.evId_comp_idCoev`: the positive cap is the adjoint of the positive cup, and
  the cup and the cap satisfy the snake identity (read by the faithful fibre `ω`).
* `snakeOf_letterCup`: the physical snake `(η^† ⊗ 1)(1 ⊗ η)` of the cup is `Q` (the cup is compressed by `Q ⊗ Q`).
* `trace_adj_mul_letterCup`: the norm of the cup at the unit is `(dim S_a)^2 dim(e R)` (the cap after the cup is the
  scalar `(dim S_a)^2` of the empty word, `unit_scalar`).
* `ptrRight_letterCup`: **the letter's standard bend**: when the trace of `Q` at the unit is `(dim S_a)^2 dim(e R)`,
  the partial trace of `η η^†` over its second leg is `Q`. The physical cup `κ` of `w` bends `η` to `G = (κ^† ⊗ 1)(1 ⊗
  η)` and `H^† = (η^† ⊗ 1)(1 ⊗ κ)` with `G H^† = Q` (the snake); `‖G‖² = ‖H‖² = ‖η‖²` (the standard physical bends), so
  `‖G - H^†‖² = 2 (‖η‖² - tr Q) = 0` by the dimension law, and `tr_2 (η η^†) = H H^† = G^† G`, which is `Q`.
* `trace_atUnit_closeLast`: **the closure of the last letter keeps the trace at the unit**: for `f : U a → U a`,
  `tr (1_U ⊗ ev_a)(f ⊗ 1_a)(1_U ⊗ coev_a) = tr f`.

**The dimension law at the letters is necessary.** The laws of a member do not force the trace of `1_a` at the unit to
be `(dim S_a)^2 dim(e R)`: take `R = ℂ ⊕ M₂(ℂ)` (`dim R = 5`), `e = 1`, one piece with `S = ℂ₊ ⊕ ℂ₋` the regular
representation of `ℤ/2`, and as actual maps the images of the `ℤ/2`-equivariant maps between the tensor powers of
`H = End(S)` under the functor `Rep(ℤ/2) → Bimod(R)` of the regular module category (`sgn` going to the swap bimodule
`M = V₁ ⊗ V₂^* ⊕ V₂ ⊗ V₁^*`, `M ⊗_R M = R`), realized inside `F(c)` for a letter `c` of dimension 6 with block
multiplicities `[[2, 2], [2, 5]]`, `ω` forgetting to `H`. Every law of a member holds, the positive bends are those
of `Φ(H) = 2 R ⊕ 2 M`, and the identity of the letter has rank `dim(2 R ⊕ 2 M) = 18` at the unit while
`rank ω(1) · dim(e R) = 4 · 5 = 20`: the positive bends of the letter are not standard (its left closure of the
identity is `(6, 3)` on the two blocks, not a scalar). The dimension law is the premise of standard positive bends of
Lemma 15.17, in the trace form of Lemma 15.24.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (sum_wordSiteIdx_two sum_wordSiteIdx_three)

variable {S : VerShared R laws} {A : PhaseAction S} {C : PhaseComp A}

/-! ## The identities, the cup and the cap of a live letter -/

/-- The identity of a word of read pieces is idempotent. -/
theorem NMor.id_comp_id_live (U : List (Fin S.pieces)) (hU : C.LiveWord U) :
    (NMor.id C U).comp (NMor.id C U) = NMor.id C U :=
  NMor.ω_injective (by rw [NMor.ω_comp, NMor.ω_id U hU, Matrix.one_mul])

/-- The identity of a word of read pieces is self-adjoint. -/
theorem NMor.adj_id_live (U : List (Fin S.pieces)) (hU : C.LiveWord U) : (NMor.id C U).adj = NMor.id C U := by
  refine NMor.ω_injective ?_
  rw [NMor.ω_adj, NMor.ω_id U hU]
  ext i j
  simp only [siteAdj, Matrix.map_apply, Matrix.transpose_apply, Matrix.one_apply]
  split_ifs with h₁ h₂ h₂ <;> simp_all

/-- A map out of `U a` is unchanged by the identity of `U` beside the identity of `a`. -/
theorem NMor.comp_id_tensor_id {U W : List (Fin S.pieces)} (a : Fin S.pieces) (hU : C.LiveWord U) (ha : C.Live a)
    (f : C.NMor (U ++ [a]) W) : f.comp ((NMor.id C U).tensor (NMor.id C [a])) = f := by
  refine NMor.ω_injective ?_
  rw [NMor.ω_comp, NMor.ω_tensor, NMor.ω_id U hU, NMor.ω_id [a] (liveWord_single ha)]
  have h1 : siteKron (1 : SiteMatrix ℂ (pieceSites S.spin S.parity) U U)
      (1 : SiteMatrix ℂ (pieceSites S.spin S.parity) [a] [a]) = 1 := by
    unfold siteKron
    rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [h1, Matrix.mul_one]

/-- The positive cup of a live letter is compressed by its identity. -/
theorem NMor.id_tensor_id_comp_coev (a : Fin S.pieces) (ha : C.Live a) :
    ((NMor.id C [a]).tensor (NMor.id C [a])).comp (NMor.coev C a) = NMor.coev C a := by
  refine NMor.ω_injective ?_
  rw [NMor.ω_comp, NMor.ω_tensor, NMor.ω_id [a] (liveWord_single ha)]
  have h1 : siteKron (1 : SiteMatrix ℂ (pieceSites S.spin S.parity) [a] [a])
      (1 : SiteMatrix ℂ (pieceSites S.spin S.parity) [a] [a]) = 1 := by
    unfold siteKron
    rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [h1, Matrix.one_mul]

/-- The positive cap of a live letter is compressed by its identity. -/
theorem NMor.ev_comp_id_tensor_id (a : Fin S.pieces) (ha : C.Live a) :
    (NMor.ev C a).comp ((NMor.id C [a]).tensor (NMor.id C [a])) = NMor.ev C a := by
  refine NMor.ω_injective ?_
  rw [NMor.ω_comp, NMor.ω_tensor, NMor.ω_id [a] (liveWord_single ha)]
  have h1 : siteKron (1 : SiteMatrix ℂ (pieceSites S.spin S.parity) [a] [a])
      (1 : SiteMatrix ℂ (pieceSites S.spin S.parity) [a] [a]) = 1 := by
    unfold siteKron
    rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [h1, Matrix.mul_one]

/-- **The positive cap is the adjoint of the positive cup.** -/
theorem NMor.adj_coev (a : Fin S.pieces) (ha : C.Live a) : (NMor.coev C a).adj = NMor.ev C a := by
  refine NMor.ω_injective ?_
  ext ⟨⟩ ⟨x, y, ⟨⟩⟩
  rw [NMor.ω_adj, NMor.ω_ev a ha]
  simp only [siteAdj, Matrix.map_apply, Matrix.transpose_apply]
  rw [NMor.ω_coev a ha]
  split_ifs <;> simp

variable (C) in
/-- `ev_a ⊗ 1 : H_a H_a H_a → H_a`. -/
def NMor.evId (a : Fin S.pieces) : C.NMor [a, a, a] [a] := (NMor.ev C a).tensor (NMor.id C [a])

/-- The fibre of the neutral evaluation-identity map of a live piece at site indices is the product
of the Kronecker deltas it prescribes. -/
theorem NMor.ω_evId (a : Fin S.pieces) (ha : C.Live a)
    (z y₁ y₂ y₃ : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    (NMor.evId C a).ω (z, ()) (y₁, (y₂, (y₃, ()))) =
      if y₃ = z then (if y₁.2 = y₂.1 ∧ y₁.1 = y₂.2 then 1 else 0) else 0 := by
  show ((NMor.ev C a).tensor (NMor.id C [a])).ω _ _ = _
  rw [NMor.ω_tensor, NMor.ω_id [a] (liveWord_single ha)]
  change ((NMor.ev C a).ω ⊗ₖ (1 : SiteMatrix ℂ (pieceSites S.spin S.parity) [a] [a])) ((), (z, ()))
    ((y₁, (y₂, ())), (y₃, ())) = _
  rw [Matrix.kroneckerMap_apply, NMor.ω_ev a ha, Matrix.one_apply]
  by_cases h : y₃ = z
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- **The snake identity of a live letter**: `(ev_a ⊗ 1)(1 ⊗ coev_a) = 1_a`. -/
theorem NMor.evId_comp_idCoev (a : Fin S.pieces) (ha : C.Live a) :
    (NMor.evId C a).comp (NMor.idCoev C a) = NMor.id C [a] := by
  refine NMor.ω_injective ?_
  rw [NMor.ω_comp, NMor.ω_id [a] (liveWord_single ha)]
  ext ⟨z, ⟨⟩⟩ ⟨z', ⟨⟩⟩
  rw [Matrix.mul_apply, sum_wordSiteIdx_three]
  conv_lhs => enter [2, y₁, 2, y₂, 2, y₃]; rw [NMor.ω_evId a ha, NMor.ω_id_tensor_coev a ha]
  rw [Finset.sum_eq_single z' (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single (z'.2, z'.1) (fun b _ hb => ?_) (by simp)]
  · rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    by_cases h : z = z'
    · subst h
      simp
    · have h' : ¬ (z'.1 = z.1 ∧ z'.2 = z.2) := fun e => h (Prod.ext e.1.symm e.2.symm)
      simp [h, h']
  · refine Finset.sum_eq_zero fun y₃ _ => ?_
    have h' : ¬ (z'.2 = b.1 ∧ z'.1 = b.2) := fun e => hb (Prod.ext e.1.symm e.2.symm)
    simp [h']

/-- **The cap after the cup of a live letter reads as `(dim S_a)^2`.** -/
theorem NMor.ω_ev_comp_coev (a : Fin S.pieces) (ha : C.Live a) :
    ((NMor.ev C a).comp (NMor.coev C a)).ω () () = ((S.spin a : ℕ) : ℂ) ^ 2 := by
  rw [NMor.ω_comp, Matrix.mul_apply, sum_wordSiteIdx_two]
  conv_lhs => enter [2, x, 2, y]; rw [NMor.ω_ev a ha, NMor.ω_coev a ha]
  have h : ∀ x : Overlap.SiteIdx (pieceSites S.spin S.parity) a,
      ∑ y : Overlap.SiteIdx (pieceSites S.spin S.parity) a,
        (if x.2 = y.1 ∧ x.1 = y.2 then (1 : ℂ) else 0) * (if x.2 = y.1 ∧ x.1 = y.2 then 1 else 0) = 1 := by
    intro x
    rw [Finset.sum_eq_single (x.2, x.1) (fun b _ hb => ?_) (by simp)]
    · simp
    · have h' : ¬ (x.2 = b.1 ∧ x.1 = b.2) := fun e => hb (Prod.ext e.1.symm e.2.symm)
      simp [h']
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-! ## The trace law on the empty word -/

/-- **An actual map of the empty word is read by `ω` as its multiple of the cut unit** (Lemma 15.17, `unit_scalar`):
`tr g = ω(g) dim(e R)` at the unit, in `ℂ`. -/
theorem trace_atUnit_nil (hA : A.Laws) (g : C.NMor [] []) :
    L.complexEmbedding (Matrix.trace (atUnit (R.regAlgebra laws) g.1)) =
      g.ω () () * L.complexEmbedding (Matrix.trace (R.leftMul C.comp)) := by
  obtain ⟨c, hc⟩ := C.unit_scalar g.1 g.2
  have hcut : ∀ {w : List (Fin R.letters)} (hw : [] = w),
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R C.comp (ocast R hw hw (oid laws [])))) =
        Matrix.trace (R.leftMul C.comp) := by
    intro w hw
    subst hw
    change Matrix.trace (atUnit (R.regAlgebra laws) (ocut R C.comp (oid laws []))) = _
    rw [atUnit_ocut, atUnit_oid_one laws, Matrix.mul_one, Matrix.trace_kronecker, Matrix.trace_one]
    simp
  have h1 : Matrix.trace (atUnit (R.regAlgebra laws) g.1) = c * Matrix.trace (R.leftMul C.comp) := by
    rw [hc, atUnit_smul, Matrix.trace_smul, smul_eq_mul, hA.projWord_nil, hcut]
  have h2 : g.ω = L.complexEmbedding c • (1 : SiteMatrix ℂ (pieceSites S.spin S.parity) [] []) := by
    change C.omega [] [] (cplx g.1) = _
    have e : cplx (c • ocut R C.comp (A.projWord [])) =
        L.complexEmbedding c • cplx (ocut R C.comp (A.projWord [])) := by
      ext y x
      simp [cplx]
    rw [hc, e, map_smul]
    exact congrArg _ (C.omega_id [] C.liveWord_nil)
  rw [h1, map_mul, h2]
  simp

/-! ## The positive cup on the neutral word of the letter -/

variable (C) in
/-- **The positive cup of a letter on its neutral word**: `Δ_a η_a` read on `w_a w_a`. -/
def letterCup (a : Fin S.pieces) : R.OMap [] (A.nw [a] ++ A.nw [a]) :=
  ocast R A.nw_nil (A.nw_append [a] [a]) (NMor.coev C a).1

/-- The letter cup of a piece is a bimodule map. -/
theorem obimod_letterCup (a : Fin S.pieces) : R.OBimod laws (C.letterCup a) :=
  obimod_ocast _ _ (C.actual_bimodule _ (NMor.coev C a).2)

/-- If a state is absorbed by a map on the left after transport, the transported state is absorbed
by the map. -/
theorem ocomp_ocast_of_compressed {n₀ n₂ w : List (Fin R.letters)} (h₀ : n₀ = []) (h₂ : n₂ = w ++ w)
    (X : R.OMap (w ++ w) (w ++ w)) (c : R.OMap n₀ n₂) (h : ocomp laws (ocast R h₂.symm h₂.symm X) c = c) :
    ocomp laws X (ocast R h₀ h₂ c) = ocast R h₀ h₂ c := by
  subst h₀ h₂
  exact h

/-- If a costate is absorbed by a map on the right after transport, the transported costate is
absorbed by the map. -/
theorem ocomp_ocast_of_compressed_adj {n₀ n₂ w : List (Fin R.letters)} (h₀ : n₀ = []) (h₂ : n₂ = w ++ w)
    (X : R.OMap (w ++ w) (w ++ w)) (c : R.OMap n₂ n₀) (h : ocomp laws c (ocast R h₂.symm h₂.symm X) = c) :
    ocomp laws (ocast R h₂ h₀ c) X = ocast R h₂ h₀ c := by
  subst h₀ h₂
  exact h

/-- The positive cup is compressed by `1_a ⊗ 1_a`. -/
theorem letterCup_compressed {a : Fin S.pieces} (ha : C.Live a) :
    ocomp laws (otensor laws (NMor.id C [a]).1 (NMor.id C [a]).1) (C.letterCup a) = C.letterCup a :=
  ocomp_ocast_of_compressed _ _ _ _ (congrArg Subtype.val (NMor.id_tensor_id_comp_coev a ha))

/-- The adjoint of the positive cup is compressed by `1_a ⊗ 1_a`. -/
theorem letterCup_adj_compressed {a : Fin S.pieces} (ha : C.Live a) :
    ocomp laws (oadj laws (C.letterCup a)) (otensor laws (NMor.id C [a]).1 (NMor.id C [a]).1) =
      oadj laws (C.letterCup a) := by
  unfold letterCup
  rw [← ocast_oadj]
  refine ocomp_ocast_of_compressed_adj _ _ _ _ ?_
  have h := congrArg Subtype.val (NMor.ev_comp_id_tensor_id a ha)
  rw [← NMor.adj_coev a ha] at h
  exact h

/-- The snake composite of transported tensor products is the snake through the transported state.
-/
theorem snakeOf_ocast_aux {w n₀ n₂ n₃ : List (Fin R.letters)} (h₀ : n₀ = []) (h₂ : n₂ = w ++ w)
    (h₁ : n₂ ++ w = n₃) (h₄ : n₀ ++ w = w) (h₅ : w ++ n₀ = w) (h₆ : w ++ n₂ = n₃) (c : R.OMap n₀ n₂)
    (e : R.OMap n₂ n₀) (he : oadj laws c = e) (Q : R.OMap w w) :
    ocomp laws (ocast R h₁ h₄ (otensor laws e Q)) (ocast R h₅ h₆ (otensor laws Q c)) =
      snakeThrough laws (ocast R h₀ h₂ c) Q := by
  subst h₀ h₂ h₁ he
  rfl

/-- **The physical snake of the positive cup is the identity of the letter.** -/
theorem snakeOf_letterCup {a : Fin S.pieces} (ha : C.Live a) :
    snakeOf laws (C.letterCup a) = (NMor.id C [a]).1 := by
  have hQ := C.actual_bimodule _ (NMor.id C [a]).2
  have hQQ := congrArg Subtype.val (NMor.id_comp_id_live [a] (liveWord_single (C := C) ha))
  rw [← snakeThrough_eq laws hQ hQQ (obimod_letterCup a) (letterCup_compressed ha) (letterCup_adj_compressed ha)]
  refine Eq.trans ?_ (congrArg Subtype.val (NMor.evId_comp_idCoev a ha))
  exact (snakeOf_ocast_aux A.nw_nil (A.nw_append [a] [a]) (A.nw_append [a, a] [a]).symm (A.nw_append [] [a]).symm
    (A.nw_append [a] []).symm (A.nw_append [a] [a, a]).symm (NMor.coev C a).1 (NMor.ev C a).1
    (congrArg Subtype.val (NMor.adj_coev a ha)) (NMor.id C [a]).1).symm

/-- The trace of `c* c` at the unit is unchanged by transporting `c` along equalities of words. -/
theorem trace_ocomp_oadj_ocast {n₀ n₂ x : List (Fin R.letters)} (h₀ : n₀ = []) (h₂ : n₂ = x) (c : R.OMap n₀ n₂) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (ocast R h₀ h₂ c)) (ocast R h₀ h₂ c))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws c) c)) := by
  subst h₀ h₂
  rfl

/-- **The norm of the positive cup at the unit is `(dim S_a)^2 dim(e R)`.** -/
theorem trace_adj_mul_letterCup (hA : A.Laws) {a : Fin S.pieces} (ha : C.Live a) :
    Matrix.trace (R.adj (atUnit (R.regAlgebra laws) (C.letterCup a)) * atUnit (R.regAlgebra laws) (C.letterCup a)) =
      ((S.spin a : ℕ) : L.K) ^ 2 * Matrix.trace (R.leftMul C.comp) := by
  have e1 : R.adj (atUnit (R.regAlgebra laws) (C.letterCup a)) * atUnit (R.regAlgebra laws) (C.letterCup a) =
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (C.letterCup a)) (C.letterCup a)) := by
    unfold ocomp
    rw [atUnit_compNode, atUnit_oadj]
  have e2 : Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (C.letterCup a)) (C.letterCup a))) =
      Matrix.trace (atUnit (R.regAlgebra laws) ((NMor.ev C a).comp (NMor.coev C a)).1) := by
    rw [← NMor.adj_coev a ha]
    exact trace_ocomp_oadj_ocast _ _ _
  apply L.complexEmbedding.injective
  rw [e1, e2, trace_atUnit_nil hA, NMor.ω_ev_comp_coev a ha, map_mul, map_pow, map_natCast]

/-- **The standard bend of a neutral letter** (Section 15): when the trace of the identity of a
live letter at the unit is `(dim S_a)^2 dim(e R)`, the partial trace of `η η^†` over the second leg of its positive cup
is the identity of the letter. -/
theorem ptrRight_letterCup (hA : A.Laws) (hs : R.Snake) (hb : R.StandardBends) {a : Fin S.pieces} (ha : C.Live a)
    (hdim : Matrix.trace (atUnit (R.regAlgebra laws) (NMor.id C [a]).1) =
      ((S.spin a : ℕ) : L.K) ^ 2 * Matrix.trace (R.leftMul C.comp)) :
    R.ptrRight (atUnit (R.regAlgebra laws) (C.letterCup a) * R.adj (atUnit (R.regAlgebra laws) (C.letterCup a))) =
      atUnit (R.regAlgebra laws) (NMor.id C [a]).1 :=
  ptrRight_eq_of_snakeOf laws hs hb (C.letterCup a) (obimod_letterCup a) _ (snakeOf_letterCup ha)
    (congrArg Subtype.val (NMor.adj_id_live [a] (liveWord_single ha)))
    (by rw [hdim, trace_adj_mul_letterCup hA ha])

/-! ## The closure of the last letter -/

/-- **A map of the member along equalities of its words.** -/
def NMor.recast {U U' W W' : List (Fin S.pieces)} (hU : U = U') (hW : W = W') (f : C.NMor U W) : C.NMor U' W' :=
  ⟨ocast R (congrArg A.nw hU) (congrArg A.nw hW) f.1, by subst hU hW; exact f.2⟩

variable (C) in
/-- **The closure of the last letter of an endomorphism** by the positive cup and cap of the letter (the neutral
partial trace of Lemma 15.24): `(1_U ⊗ ev_a)(f ⊗ 1_a)(1_U ⊗ coev_a) : U → U` for `f : U a → U a`. -/
def closeLast (U : List (Fin S.pieces)) (a : Fin S.pieces) (f : C.NMor (U ++ [a]) (U ++ [a])) : C.NMor U U :=
  NMor.recast (List.append_nil U) (List.append_nil U)
    (((NMor.id C U).tensor (NMor.ev C a)).comp
      ((NMor.recast (List.append_assoc U [a] [a]) (List.append_assoc U [a] [a]) (f.tensor (NMor.id C [a]))).comp
        ((NMor.id C U).tensor (NMor.coev C a))))

/-- The trace of the closure through transported data is the trace of the closure of the
untransported data. -/
theorem trace_closeThrough_ocast_aux {nU na n₀ n₂ nU₀ nU₂ nU₁ nU₁' : List (Fin R.letters)} (h₀ : n₀ = [])
    (h₂ : n₂ = na ++ na) (hU₀ : nU ++ n₀ = nU₀) (hU₂ : nU ++ n₂ = nU₂) (hU₁ : nU ++ na = nU₁)
    (hU₁' : nU₁ ++ na = nU₁') (hA : nU₁' = nU₂) (P : R.OMap nU nU) (Q : R.OMap na na) (c : R.OMap n₀ n₂)
    (F : R.OMap nU₁ nU₁) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (ocast R hU₂ hU₀ (otensor laws P (oadj laws c)))
      (ocomp laws (ocast R hA hA (ocast R hU₁' hU₁' (otensor laws F Q))) (ocast R hU₀ hU₂ (otensor laws P c))))) =
      Matrix.trace (atUnit (R.regAlgebra laws)
        (closeThrough laws P Q (ocast R h₀ h₂ c) (ocast R hU₁.symm hU₁.symm F))) := by
  subst h₀ h₂ hU₀ hU₂ hU₁ hU₁'
  rfl

/-- If `F` absorbs the transport of `X` on the right, the back-transport of `F` absorbs `X` on the
    right. -/
theorem ocomp_ocast_of_comp {x y : List (Fin R.letters)} (h : x = y) (F : R.OMap y y) (X : R.OMap x x)
    (hF : ocomp laws F (ocast R h h X) = F) : ocomp laws (ocast R h.symm h.symm F) X = ocast R h.symm h.symm F := by
  subst h
  exact hF

/-- **The closure of the last letter keeps the trace at the unit** (Section 15): on a word of read
pieces followed by a live letter whose identity has trace `(dim S_a)^2 dim(e R)` at the unit,
`tr (1_U ⊗ ev_a)(f ⊗ 1_a)(1_U ⊗ coev_a) = tr f`. -/
theorem trace_atUnit_closeLast (hA : A.Laws) (hs : R.Snake) (hb : R.StandardBends) {U : List (Fin S.pieces)}
    (hU : C.LiveWord U) {a : Fin S.pieces} (ha : C.Live a)
    (hdim : Matrix.trace (atUnit (R.regAlgebra laws) (NMor.id C [a]).1) =
      ((S.spin a : ℕ) : L.K) ^ 2 * Matrix.trace (R.leftMul C.comp))
    (f : C.NMor (U ++ [a]) (U ++ [a])) :
    Matrix.trace (atUnit (R.regAlgebra laws) (C.closeLast U a f).1) =
      Matrix.trace (atUnit (R.regAlgebra laws) f.1) := by
  have hP := C.actual_bimodule _ (NMor.id C U).2
  have hPP := congrArg Subtype.val (NMor.id_comp_id_live U hU)
  have hQ := C.actual_bimodule _ (NMor.id C [a]).2
  have hQQ := congrArg Subtype.val (NMor.id_comp_id_live [a] (liveWord_single (C := C) ha))
  have hFQ := ocomp_ocast_of_comp (A.nw_append U [a]).symm f.1 _
    (congrArg Subtype.val (NMor.comp_id_tensor_id a hU ha f))
  have hclose := trace_atUnit_closeThrough_eq laws hP hPP hQ (obimod_letterCup a)
    (ocomp_oid_otensor_of_compressed laws hQ hQQ (letterCup_compressed ha)) (ptrRight_letterCup hA hs hb ha hdim)
    _ hFQ
  rw [trace_atUnit_ocast] at hclose
  unfold closeLast NMor.recast
  rw [trace_atUnit_ocast, ← hclose]
  change Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws ((NMor.id C U).tensor (NMor.ev C a)).1 _)) = _
  rw [← NMor.adj_coev a ha]
  exact trace_closeThrough_ocast_aux A.nw_nil (A.nw_append [a] [a]) (A.nw_append U []).symm
    (A.nw_append U [a, a]).symm (A.nw_append U [a]).symm (A.nw_append (U ++ [a]) [a]).symm
    (congrArg A.nw (List.append_assoc U [a] [a])) _ _ _ _

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
