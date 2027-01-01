module

public import SymPlGH.Evaluation.Odd.Record.RouteLift
public import SymPlGH.Evaluation.Odd.Record.PlacedCycle
public import SymPlGH.Evaluation.Odd.Record.NeutralWordAt

/-!
# Routings with units at a member of the phase calculation, and their composites at a cut

See Section 15.

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.routeUnits`, `PhaseComp.routeOf`: the canonical routing with units of a selection of the positions of a
  word, from the selected letters;
* `PhaseComp.ActsAsRoute`: a map acting on the fibre as a graded routing with units on the rest; the canonical
  routing does (`routeUnits_acts`), composites act as the composite routing (`ActsAsRoute.comp`,
  `ActsAsRoute.idTensorWord`), and on a word of read pieces such a map is determined by the routing
  (`ActsAsRoute.unique`);
* `PhaseComp.routeUnits_cut`: **on a word of read pieces the canonical routing factors at a cut** as the routing of
  the first part followed by the selected letters of the second part, then the identity of the first part with the
  routing of the second part.

In a family of members, the transport along a word reaching `k` from `i` carries the identities, symmetries, units,
products, composites and tensor products at `k` to those at `i` (`PhaseFamily.TauRel`), hence the canonical routing
at `k` to the canonical routing at `i` (`PhaseFamily.tau_routeOf`), with no condition on the pieces read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx sgn)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (shiftFun appendFun siteKron_cons_apply)
open VerShared (kronUnit kronW kronUnit_eq_kronW kronW_mul kronW_conjTranspose gradedRoute_append' routeValid_appendFun'
  gradedRoute_castSrc conj_kronUnit_assoc blockOp_kronUnit selWord restWord selRoute routeValid_selRoute
  routeValid_appendId selWord_cut restWord_cut cutRoute_eq selRt selMid inlPos inrPos selFin)
open VerShared (RouteValid gradedRoute gradedRoute_congr gradedRoute_mul gradedRoute_id opCoords blockOp
  conj_shift_apply opCoords_cons siteKron_opCoords exists_opCoords siteAppendEquiv_nil_castV)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The canonical routing with units at a member -/

variable (C) in
/-- **The canonical routing with units at the member** (Section 15): the routing of `B` from the selected letters
followed by the other letters, composed with the units of the other letters. -/
def routeUnits (B : List (Fin V.pieces)) (sel : Fin B.length → Bool) : Option (C.NMor (selWord B sel) B) :=
  (routeMor C (selWord B sel ++ restWord B sel) B (List.ofFn fun b : Fin B.length => selRoute B sel b)).map
    fun φ => φ.comp (NMor.castSrc C (List.append_nil (selWord B sel)).symm
      ((NMor.id C (selWord B sel)).tensor (NMor.unitWord C (restWord B sel))))

/-- **The canonical routing with units exists.** -/
theorem routeUnits_isSome (B : List (Fin V.pieces)) (sel : Fin B.length → Bool) :
    ∃ ψ, C.routeUnits B sel = some ψ := by
  let ord : List ℕ := List.ofFn fun b : Fin B.length => selRoute B sel b
  have hord : ∀ p < B.length, ord.getD p 0 = selRoute B sel p := fun p hp => by
    simp [ord, List.getD_eq_getElem?_getD, hp]
  have hnd : ord.Nodup := List.nodup_ofFn.mpr fun a b h =>
    Fin.ext ((routeValid_selRoute B sel).inj a a.isLt b b.isLt h)
  have hv : RouteValid (selWord B sel ++ restWord B sel) B (fun p => ord.getD p 0) :=
    (routeValid_selRoute B sel).congr fun p hp => (hord p hp).symm
  obtain ⟨φ, hφ⟩ := routeMor_exists (C := C) B (selWord B sel ++ restWord B sel) ord hnd List.length_ofFn hv
  refine ⟨φ.comp (NMor.castSrc C (List.append_nil (selWord B sel)).symm
    ((NMor.id C (selWord B sel)).tensor (NMor.unitWord C (restWord B sel)))), ?_⟩
  simp only [routeUnits]
  erw [hφ]
  rfl

variable (C) in
/-- **The canonical routing of a word from a selection of natural positions** at the member. -/
def routeOf (B : List (Fin V.pieces)) (s : ℕ → Bool) : C.NMor (selWord B (selFin B s)) B :=
  Classical.choose (routeUnits_isSome (C := C) B (selFin B s))

/-- The route units at the selection of `s` are the route of `s`. -/
theorem routeOf_spec (B : List (Fin V.pieces)) (s : ℕ → Bool) :
    C.routeUnits B (selFin B s) = some (C.routeOf B s) :=
  Classical.choose_spec (routeUnits_isSome (C := C) B (selFin B s))

/-- The routes of equal words are heterogeneously equal. -/
theorem routeOf_val_heq {B B' : List (Fin V.pieces)} (h : B = B') (s : ℕ → Bool) :
    HEq (C.routeOf B s).1 (C.routeOf B' s).1 := by
  subst h
  rfl

/-- The value of a map transported along an equality of its source word. -/
alias NMor.castSrc_val := SymPlGH.Evaluation.Odd.Record.PhaseComp.NMor.heq_castSrc

/-! ## Maps acting as routings with units -/

/-- **A map acting as a routing with units on the rest** (Lemma 15.24: the remaining inputs pass the earlier
letters by their supplied passages): when `W rest` is a word of pieces read at the member, `ω(ψ)` sends the
coordinates of an operator `X` of `S_W` to those of `G (X ⊗ 1_rest) G^*`, `G` the graded routing of `W rest` onto
`U` by `f`. -/
def ActsAsRoute {W U : List (Fin V.pieces)} (ψ : C.NMor W U) (rest : List (Fin V.pieces)) (f : ℕ → ℕ) : Prop :=
  C.LiveWord (W ++ rest) → ∀ X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ,
    ψ.ω * opCoords W X =
      opCoords U (gradedRoute (W ++ rest) U f * kronUnit W rest X * (gradedRoute (W ++ rest) U f)ᴴ)

/-- Acting as a route is preserved by changing the routing function where it is not read. -/
theorem ActsAsRoute.congr {W U rest : List (Fin V.pieces)} {ψ : C.NMor W U} {f f' : ℕ → ℕ}
    (h : ActsAsRoute ψ rest f) (hff : ∀ p < U.length, f p = f' p) : ActsAsRoute ψ rest f' := by
  intro hl X
  rw [h hl X, gradedRoute_congr (W ++ rest) U hff]

/-- **A map acting as a routing with units is determined by the routing** on a word of read pieces (`ω` is faithful;
every coordinate vector is the coordinate vector of an operator). -/
theorem ActsAsRoute.unique {W U rest : List (Fin V.pieces)} {ψ ψ' : C.NMor W U} {f f' : ℕ → ℕ}
    (h : ActsAsRoute ψ rest f) (h' : ActsAsRoute ψ' rest f') (hl : C.LiveWord (W ++ rest))
    (hff : ∀ p < U.length, f p = f' p) : ψ = ψ' := by
  classical
  apply NMor.ω_injective
  ext z c
  obtain ⟨X, hX⟩ := exists_opCoords (V := V) (U := W)
    (Matrix.of fun (c' : WordSiteIdx (pieceSites V.spin V.parity) W)
      (_ : WordSiteIdx (pieceSites V.spin V.parity) []) => if c' = c then (1 : ℂ) else 0)
  have e : ∀ ψ₀ : C.NMor W U, ψ₀.ω z c = (ψ₀.ω * opCoords W X) z () := by
    intro ψ₀
    rw [← hX, Matrix.mul_apply]
    simp
  rw [e ψ, e ψ', h hl X, h' hl X, gradedRoute_congr (W ++ rest) U hff]

/-- The fibre of a map with its source rewritten along an equality of words. -/
theorem ω_castSrc {W W' U : List (Fin V.pieces)} (h : W = W') (f : C.NMor W' U) :
    (NMor.castSrc C h f).ω =
      f.ω.submatrix id (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) h) c) := by
  subst h
  rfl

/-- **The identity of a word of read pieces tensored with a state, on coordinate vectors**:
`ω(1_W ⊗ u) v = v ⊗ ω(u)`. -/
theorem ω_unitTensor_mul (W : List (Fin V.pieces)) (hW : C.LiveWord W) {rest : List (Fin V.pieces)}
    (u : C.NMor [] rest) (v : SiteMatrix ℂ (pieceSites V.spin V.parity) [] W) :
    (NMor.castSrc C (List.append_nil W).symm ((NMor.id C W).tensor u)).ω * v = siteKron v u.ω := by
  rw [ω_castSrc, NMor.ω_tensor, NMor.ω_id W hW]
  ext z w
  rw [Matrix.mul_apply]
  have hs : ∀ c : WordSiteIdx (pieceSites V.spin V.parity) W,
      (siteKron (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) W W) u.ω).submatrix id
        (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) (List.append_nil W).symm) c) z c * v c w =
      if (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W rest z).1 = c then
        u.ω (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W rest z).2 () * v c w else 0 := by
    intro c
    simp only [Matrix.submatrix_apply, id, siteKron, Matrix.kroneckerMap_apply]
    erw [siteAppendEquiv_nil_castV W c]
    by_cases h : (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W rest z).1 = c
    · subst h
      rw [ite_eq_left rfl]
      erw [Matrix.one_apply_eq, one_mul]
    · simp only [h, ↓reduceIte, Matrix.one_apply_ne h, zero_mul]
  simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [mul_comm]

/-- **The units of a word read as the identity operator**, on a word of read pieces. -/
theorem ω_unitTensor_opCoords (W rest : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ)
    (hl : C.LiveWord (W ++ rest)) :
    (NMor.castSrc C (List.append_nil W).symm ((NMor.id C W).tensor (NMor.unitWord C rest))).ω * opCoords W X =
      opCoords (W ++ rest) (kronUnit W rest X) := by
  rw [ω_unitTensor_mul W (LiveWord.left hl), NMor.ω_unitWord_eq rest (LiveWord.right hl),
    siteKron_opCoords W rest X 1 (fun r c h => by
    rw [Matrix.one_apply] at h
    split_ifs at h with hrc
    · rw [hrc]
    · exact absurd rfl h)]
  rfl

/-- **The canonical routing with units acts as the selection routing** (Section 15). -/
theorem routeUnits_acts (B : List (Fin V.pieces)) (sel : Fin B.length → Bool) (ψ : C.NMor (selWord B sel) B)
    (hψ : C.routeUnits B sel = some ψ) : ActsAsRoute ψ (restWord B sel) (selRoute B sel) := by
  simp only [routeUnits, Option.map_eq_some_iff] at hψ
  obtain ⟨φ, hφ, rfl⟩ := hψ
  have hnd : (List.ofFn fun b : Fin B.length => selRoute B sel b).Nodup := List.nodup_ofFn.mpr fun a b h =>
    Fin.ext ((routeValid_selRoute B sel).inj a a.isLt b b.isLt h)
  obtain ⟨-, -, hc, -⟩ := routeMor_spec B (selWord B sel ++ restWord B sel) _ φ hnd hφ
  have hc' : ConjBy φ (selRoute B sel) := hc.congr fun p hp => by
    simp [List.getD_eq_getElem?_getD, hp]
  intro hl X
  rw [NMor.ω_comp, Matrix.mul_assoc, ω_unitTensor_opCoords _ _ X hl, hc' hl (kronUnit _ _ X)]

/-- **Composites of maps acting as routings act as the composite routing** (Section 15). -/
theorem ActsAsRoute.comp {W M U r₁ r₂ : List (Fin V.pieces)} {ψ₁ : C.NMor W M} {ψ₂ : C.NMor M U}
    {f₁ f₂ : ℕ → ℕ} (hv₁ : RouteValid (W ++ r₁) M f₁) (hv₂ : RouteValid (M ++ r₂) U f₂)
    (h₁ : ActsAsRoute ψ₁ r₁ f₁) (h₂ : ActsAsRoute ψ₂ r₂ f₂) :
    ActsAsRoute (ψ₂.comp ψ₁) (r₁ ++ r₂) (fun p => appendFun M.length f₁ (fun q => q) (f₂ p)) := by
  intro hl X
  have hl₁ : C.LiveWord (W ++ r₁) := fun p hp => hl p (by
    simp only [List.mem_append] at hp ⊢
    tauto)
  have hr₂ : C.LiveWord r₂ := fun p hp => hl p (by simp [hp])
  rw [NMor.ω_comp, Matrix.mul_assoc, h₁ hl₁ X, h₂ (LiveWord.append (routeValid_liveWord hv₁ hl₁) hr₂)]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have hG₁ : kronW (gradedRoute (W ++ r₁) M f₁) (1 : Matrix (WordIdx V.spin r₂) (WordIdx V.spin r₂) ℂ) =
      gradedRoute ((W ++ r₁) ++ r₂) (M ++ r₂) (appendFun M.length f₁ (fun q => q)) := by
    rw [gradedRoute_append' r₂ r₂ hv₁, gradedRoute_id r₂ (f := fun q => q) (fun _ _ => rfl)]
  have hk : kronUnit M r₂ (gradedRoute (W ++ r₁) M f₁ * kronUnit W r₁ X * (gradedRoute (W ++ r₁) M f₁)ᴴ) =
      gradedRoute ((W ++ r₁) ++ r₂) (M ++ r₂) (appendFun M.length f₁ (fun q => q)) *
        kronUnit (W ++ r₁) r₂ (kronUnit W r₁ X) *
        (gradedRoute ((W ++ r₁) ++ r₂) (M ++ r₂) (appendFun M.length f₁ (fun q => q)))ᴴ := by
    rw [← hG₁, kronW_conjTranspose, Matrix.conjTranspose_one, kronUnit_eq_kronW, kronUnit_eq_kronW,
      kronUnit_eq_kronW, kronW_mul, kronW_mul, Matrix.mul_one, Matrix.mul_one]
  have hv₁' := routeValid_appendFun' r₂ hv₁
  rw [hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gradedRoute_mul hv₁' hv₂, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, gradedRoute_mul hv₁' hv₂, conj_kronUnit_assoc]

/-- Acting as a route is preserved by casting the source. -/
theorem ActsAsRoute.castSrc {W W' U rest : List (Fin V.pieces)} (h : W = W') {ψ : C.NMor W' U} {f : ℕ → ℕ}
    (hψ : ActsAsRoute ψ rest f) : ActsAsRoute (NMor.castSrc C h ψ) rest f := by
  subst h
  exact hψ

/-- **Determination along an equality of the rests.** -/
theorem ActsAsRoute.unique' {W U rest rest' : List (Fin V.pieces)} {ψ ψ' : C.NMor W U} {f f' : ℕ → ℕ}
    (h : ActsAsRoute ψ rest f) (h' : ActsAsRoute ψ' rest' f') (hr : rest = rest') (hl : C.LiveWord (W ++ rest))
    (hff : ∀ p < U.length, f p = f' p) : ψ = ψ' := by
  subst hr
  exact h.unique h' hl hff

/-- **A map acting as a routing, tensored with the identity of a letter in front.** -/
theorem ActsAsRoute.idTensor (u : Fin V.pieces) {W U rest : List (Fin V.pieces)} {ψ : C.NMor W U} {f : ℕ → ℕ}
    (hc : ActsAsRoute ψ rest f) : ActsAsRoute ((NMor.id C [u]).tensor ψ) rest (shiftFun f) := by
  intro hl X
  have hu : C.Live u := hl u (by simp)
  have hWr : C.LiveWord (W ++ rest) := fun p hp => hl p (by
    simp only [List.mem_append, List.mem_singleton] at hp ⊢
    tauto)
  have key : ∀ (z₁ : Overlap.SiteIdx (pieceSites V.spin V.parity) u)
      (zr : WordSiteIdx (pieceSites V.spin V.parity) U)
      (u₀ : WordSiteIdx (pieceSites V.spin V.parity) []),
      (((NMor.id C [u]).tensor ψ).ω * opCoords ([u] ++ W) X)
          ((z₁, zr) : WordSiteIdx (pieceSites V.spin V.parity) ([u] ++ U)) u₀ =
        opCoords ([u] ++ U) (gradedRoute (([u] ++ W) ++ rest) ([u] ++ U) (shiftFun f) *
          kronUnit ([u] ++ W) rest X * (gradedRoute (([u] ++ W) ++ rest) ([u] ++ U) (shiftFun f))ᴴ) (z₁, zr) u₀ := by
    intro z₁ zr u₀
    have hL : (((NMor.id C [u]).tensor ψ).ω * opCoords ([u] ++ W) X)
        ((z₁, zr) : WordSiteIdx (pieceSites V.spin V.parity) ([u] ++ U)) u₀ =
        sgn ℂ (V.parity u z₁.2.val * Overlap.wordParity (pieceSites V.spin V.parity) zr) *
          (ψ.ω * opCoords W (blockOp X z₁.1 z₁.2)) zr () := by
      rw [Matrix.mul_apply, NMor.ω_tensor, NMor.ω_id [u] (liveWord_single hu)]
      refine (Fintype.sum_prod_type _).trans ?_
      rw [Finset.sum_eq_single z₁]
      · rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun cr _ => ?_
        rw [siteKron_cons_apply, Matrix.one_apply_eq, one_mul, opCoords_cons, ← mul_assoc,
          NMor.ω_even_entry, mul_assoc]
      · intro c₁ _ hc₁
        refine Finset.sum_eq_zero fun cr _ => ?_
        rw [siteKron_cons_apply, Matrix.one_apply_ne (fun e => hc₁ (congrArg Prod.fst e).symm),
          zero_mul, zero_mul]
      · simp
    have hR : opCoords ([u] ++ U) (gradedRoute (([u] ++ W) ++ rest) ([u] ++ U) (shiftFun f) *
          kronUnit ([u] ++ W) rest X * (gradedRoute (([u] ++ W) ++ rest) ([u] ++ U) (shiftFun f))ᴴ)
          ((z₁, zr) : WordSiteIdx (pieceSites V.spin V.parity) ([u] ++ U)) u₀ =
        sgn ℂ (V.parity u z₁.2.val * Overlap.wordParity (pieceSites V.spin V.parity) zr) *
          opCoords U (gradedRoute (W ++ rest) U f * kronUnit W rest (blockOp X z₁.1 z₁.2) *
            (gradedRoute (W ++ rest) U f)ᴴ) zr () := by
      rw [opCoords_cons]
      congr 2
      ext r c
      rw [← blockOp_kronUnit u W rest X z₁.1 z₁.2]
      exact conj_shift_apply u (W ++ rest) U f (kronUnit ([u] ++ W) rest X) z₁.1 z₁.2 r c
    exact hL.trans ((congrArg _ (congrFun (congrFun (hc hWr _) zr) ())).trans hR.symm)
  ext z u₀
  exact key z.1 z.2 u₀

/-- The identity of the empty word tensored with a map reads as the map. -/
theorem NMor.ω_id_nil_tensor {W U : List (Fin V.pieces)} (φ : C.NMor W U) :
    ((NMor.id C []).tensor φ).ω = φ.ω := by
  rw [NMor.ω_tensor, NMor.ω_id [] C.liveWord_nil]
  ext z x
  simp [siteKron, Overlap.siteAppendEquiv]

/-- On a word of read pieces, the identity of `u P` tensored with a map reads as the identity of `u` tensored with
that of `P` and the map. -/
theorem NMor.ω_id_cons_tensor (u : Fin V.pieces) (P : List (Fin V.pieces)) {W U : List (Fin V.pieces)}
    (φ : C.NMor W U) (h : C.LiveWord (u :: P)) :
    ((NMor.id C (u :: P)).tensor φ).ω = ((NMor.id C [u]).tensor ((NMor.id C P).tensor φ)).ω := by
  have hu : C.Live u := h u (by simp)
  have hP : C.LiveWord P := fun q hq => h q (by simp [hq])
  rw [NMor.ω_tensor, NMor.ω_tensor, NMor.ω_tensor, NMor.ω_id (u :: P) h, NMor.ω_id [u] (liveWord_single hu),
    NMor.ω_id P hP]
  ext ⟨z₁, zr⟩ ⟨x₁, xr⟩
  rw [siteKron_cons_apply]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Overlap.siteAppendEquiv,
    Equiv.trans_apply, Equiv.prodAssoc_symm_apply]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **A map acting as a routing, tensored with the identity of a word in front.** -/
theorem ActsAsRoute.idTensorWord : ∀ (P : List (Fin V.pieces)) {W U rest : List (Fin V.pieces)} {ψ : C.NMor W U}
    {f : ℕ → ℕ}, ActsAsRoute ψ rest f →
      ActsAsRoute ((NMor.id C P).tensor ψ) rest (appendFun P.length (fun p => p) f)
  | [], W, U, rest, ψ, f, hc => by
    have hfun : ∀ p, appendFun ([] : List (Fin V.pieces)).length (fun p => p) f p = f p := fun p => by
      simp [appendFun]
    intro hl X
    have h := hc hl X
    rw [NMor.ω_id_nil_tensor, gradedRoute_congr (([] ++ W) ++ rest) ([] ++ U) (fun p _ => hfun p)]
    exact h
  | u :: P, W, U, rest, ψ, f, hc => by
    have hc' := ActsAsRoute.idTensorWord P hc
    have hfun : ∀ p, shiftFun (appendFun P.length (fun p => p) f) p =
        appendFun (u :: P).length (fun p => p) f p := fun p => by
      rcases p with _ | p
      · simp [shiftFun, appendFun]
      · simp only [shiftFun, appendFun, List.length_cons, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
        split_ifs <;> omega
    intro hl X
    have h := ((hc'.idTensor u).congr (fun p _ => hfun p)) hl X
    rw [NMor.ω_id_cons_tensor u P ψ (fun q hq => hl q (List.mem_append_left _ (List.mem_append_left _ hq)))]
    exact h

/-! ## The canonical routing at a cut -/

/-- **On a word of read pieces the canonical routing with units factors at a cut** (Lemma 15.24: both
compatible end supports are kept): the routing of `P Q` from its selected letters is the routing of `P W''` from the
selected letters of `P` followed by the wires `W''` (the selected letters of `Q`), then the identity of `P` with the
routing of `Q` from `W''`. -/
theorem routeUnits_cut (P Q : List (Fin V.pieces)) (sel : Fin (P ++ Q).length → Bool)
    (ψ : C.NMor (selWord (P ++ Q) sel) (P ++ Q))
    (ψ₁ : C.NMor (selWord (P ++ selWord Q (selRt P Q sel)) (selMid P Q sel)) (P ++ selWord Q (selRt P Q sel)))
    (ψ₂ : C.NMor (selWord Q (selRt P Q sel)) Q) (h : C.routeUnits (P ++ Q) sel = some ψ)
    (h₁ : C.routeUnits (P ++ selWord Q (selRt P Q sel)) (selMid P Q sel) = some ψ₁)
    (h₂ : C.routeUnits Q (selRt P Q sel) = some ψ₂) (hPQ : C.LiveWord (P ++ Q)) :
    ψ = NMor.castSrc C (selWord_cut P Q sel) (((NMor.id C P).tensor ψ₂).comp ψ₁) := by
  have a := routeUnits_acts _ _ ψ h
  have a₁ := routeUnits_acts _ _ ψ₁ h₁
  have a₂ := (routeUnits_acts Q _ ψ₂ h₂).idTensorWord P
  have hv₁ := routeValid_selRoute (P ++ selWord Q (selRt P Q sel)) (selMid P Q sel)
  have hv₂ : RouteValid ((P ++ selWord Q (selRt P Q sel)) ++ restWord Q (selRt P Q sel)) (P ++ Q)
      (appendFun P.length (fun p => p) (selRoute Q (selRt P Q sel))) :=
    (routeValid_appendId P (routeValid_selRoute Q (selRt P Q sel))).castSrc (List.append_assoc _ _ _)
  have ac := (ActsAsRoute.comp hv₁ hv₂ a₁ a₂).castSrc (selWord_cut P Q sel)
  exact a.unique' ac (restWord_cut P Q sel) (routeValid_liveWord_src (routeValid_selRoute (P ++ Q) sel) hPQ)
    fun p hp => (cutRoute_eq P Q sel p hp).symm

/-- **The factorization of the canonical routing at a cut** (`routeUnits_cut`), for selections of the two factors
given pointwise, read on the underlying maps. -/
theorem routeUnits_cut_heq (P Q : List (Fin V.pieces)) (sel : Fin (P ++ Q).length → Bool)
    (sel₂ : Fin Q.length → Bool) (hsel₂ : ∀ j, sel₂ j = sel (inrPos P Q j))
    (sel₁ : Fin (P ++ selWord Q sel₂).length → Bool)
    (hsel₁ : ∀ q, sel₁ q = if h : q.val < P.length then sel (inlPos P Q ⟨q.val, h⟩) else true)
    (ψ : C.NMor (selWord (P ++ Q) sel) (P ++ Q))
    (ψ₁ : C.NMor (selWord (P ++ selWord Q sel₂) sel₁) (P ++ selWord Q sel₂))
    (ψ₂ : C.NMor (selWord Q sel₂) Q) (h : C.routeUnits (P ++ Q) sel = some ψ)
    (h₁ : C.routeUnits (P ++ selWord Q sel₂) sel₁ = some ψ₁) (h₂ : C.routeUnits Q sel₂ = some ψ₂)
    (hPQ : C.LiveWord (P ++ Q)) :
    HEq ψ.1 (((NMor.id C P).tensor ψ₂).comp ψ₁).1 := by
  obtain rfl : sel₂ = selRt P Q sel := funext hsel₂
  obtain rfl : sel₁ = selMid P Q sel := funext hsel₁
  rw [routeUnits_cut P Q sel ψ ψ₁ ψ₂ h h₁ h₂ hPQ]
  exact NMor.castSrc_val _ _

end PhaseComp

/-! ## Transports of structure maps -/

namespace PhaseFamily

open VerShared (selWord restWord selRoute selFin)

variable {V : VerShared R laws} {A : PhaseAction V} {F : PhaseFamily A}

/-- **The transport along `Lw` of a map at `k` is a map at `i`.** -/
def TauRel {i k : F.ι} (Lw : List (Fin V.pieces)) {U W : List (Fin V.pieces)} (f : (F.F k).NMor U W)
    (g : (F.F i).NMor U W) : Prop :=
  F.tau Lw U W f.1 = g.1

section TauRel

variable (hF : F.Laws) {i k : F.ι} {Lw : List (Fin V.pieces)} (htr : F.trm i Lw = some k)
include hF htr

/-- The identities of two members are related by the transport. -/
theorem tauRel_id (U : List (Fin V.pieces)) : TauRel Lw (PhaseComp.NMor.id (F.F k) U) (PhaseComp.NMor.id (F.F i) U) :=
  hF.tau_id i Lw k htr U

/-- The symmetries of two members are related by the transport. -/
theorem tauRel_symm (a c : Fin V.pieces) :
    TauRel Lw (PhaseComp.NMor.symm (F.F k) a c) (PhaseComp.NMor.symm (F.F i) a c) :=
  hF.tau_symm i Lw k htr a c

/-- The units of two members are related by the transport. -/
theorem tauRel_unit (a : Fin V.pieces) :
    TauRel Lw (PhaseComp.NMor.unit (F.F k) a) (PhaseComp.NMor.unit (F.F i) a) :=
  hF.tau_unit i Lw k htr a

/-- The transport relation is preserved by composition. -/
theorem TauRel.comp {U W X : List (Fin V.pieces)} {g : (F.F k).NMor W X} {f : (F.F k).NMor U W}
    {g' : (F.F i).NMor W X} {f' : (F.F i).NMor U W} (hg : TauRel Lw g g') (hf : TauRel Lw f f') :
    TauRel Lw (g.comp f) (g'.comp f') := by
  show F.tau Lw U X (ocomp laws g.1 f.1) = ocomp laws g'.1 f'.1
  rw [hF.tau_comp i Lw k htr f.1 g.1 f.2 g.2, hg, hf]

/-- The transport relation is preserved by tensor products. -/
theorem TauRel.tensor {U W U' W' : List (Fin V.pieces)} {f : (F.F k).NMor U W} {g : (F.F k).NMor U' W'}
    {f' : (F.F i).NMor U W} {g' : (F.F i).NMor U' W'} (hf : TauRel Lw f f') (hg : TauRel Lw g g') :
    TauRel Lw (f.tensor g) (f'.tensor g') := by
  show F.tau Lw (U ++ U') (W ++ W') (ocast R (A.nw_append U U').symm (A.nw_append W W').symm (otensor laws f.1 g.1)) =
    ocast R (A.nw_append U U').symm (A.nw_append W W').symm (otensor laws f'.1 g'.1)
  rw [hF.tau_tensor i Lw k htr f.1 g.1 f.2 g.2, hf, hg]

omit hF htr in
/-- The transport relation is preserved by casting the source. -/
theorem TauRel.castSrc {W W' X : List (Fin V.pieces)} (h : W = W') {f : (F.F k).NMor W' X}
    {f' : (F.F i).NMor W' X} (hf : TauRel Lw f f') :
    TauRel Lw (PhaseComp.NMor.castSrc (F.F k) h f) (PhaseComp.NMor.castSrc (F.F i) h f') := by
  subst h
  exact hf

/-- The moves to the left of two members are related by the transport. -/
theorem tauRel_moveLeft (a : Fin V.pieces) : ∀ U W : List (Fin V.pieces),
    TauRel Lw (PhaseComp.NMor.moveLeft (F.F k) a U W) (PhaseComp.NMor.moveLeft (F.F i) a U W)
  | [], W => tauRel_id hF htr (a :: W)
  | b :: U, W =>
    TauRel.comp hF htr (TauRel.tensor hF htr (tauRel_symm hF htr b a) (tauRel_id hF htr (U ++ W)))
      (TauRel.tensor hF htr (tauRel_id hF htr [b]) (tauRel_moveLeft a U W))

/-- The unit words of two members are related by the transport. -/
theorem tauRel_unitWord : ∀ U : List (Fin V.pieces),
    TauRel Lw (PhaseComp.NMor.unitWord (F.F k) U) (PhaseComp.NMor.unitWord (F.F i) U)
  | [] => tauRel_id hF htr []
  | a :: U => TauRel.tensor hF htr (tauRel_unit hF htr a) (tauRel_unitWord U)

/-- The route maps of two members are related by the transport. -/
theorem tauRel_routeMor : ∀ (U W : List (Fin V.pieces)) (ord : List ℕ) (φ : (F.F k).NMor W U)
    (φ' : (F.F i).NMor W U), PhaseComp.routeMor (F.F k) W U ord = some φ →
      PhaseComp.routeMor (F.F i) W U ord = some φ' → TauRel Lw φ φ'
  | [], W, [], φ, φ', h, h' => by
    simp only [PhaseComp.routeMor] at h h'
    split_ifs at h h' with hW
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj h'
    exact TauRel.castSrc hW (tauRel_id hF htr [])
  | [], W, _ :: _, φ, φ', h, _ => by simp [PhaseComp.routeMor] at h
  | _ :: _, W, [], φ, φ', h, _ => by simp [PhaseComp.routeMor] at h
  | u :: U, W, q :: ord, φ, φ', h, h' => by
    simp only [PhaseComp.routeMor] at h h'
    split_ifs at h h' with hq
    obtain ⟨φ₀, hφ₀, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨φ₀', hφ₀', rfl⟩ := Option.map_eq_some_iff.mp h'
    exact TauRel.comp hF htr (TauRel.tensor hF htr (tauRel_id hF htr [u])
        (tauRel_routeMor U _ _ φ₀ φ₀' hφ₀ hφ₀'))
      (TauRel.castSrc _ (tauRel_moveLeft hF htr u _ _))

/-- The route units of two members are related by the transport. -/
theorem tauRel_routeUnits (B : List (Fin V.pieces)) (sel : Fin B.length → Bool) (ψ : (F.F k).NMor (selWord B sel) B)
    (ψ' : (F.F i).NMor (selWord B sel) B) (h : (F.F k).routeUnits B sel = some ψ)
    (h' : (F.F i).routeUnits B sel = some ψ') : TauRel Lw ψ ψ' := by
  simp only [PhaseComp.routeUnits, Option.map_eq_some_iff] at h h'
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨φ', hφ', rfl⟩ := h'
  exact TauRel.comp hF htr (tauRel_routeMor hF htr _ _ _ φ φ' hφ hφ')
    (TauRel.castSrc _ (TauRel.tensor hF htr (tauRel_id hF htr _) (tauRel_unitWord hF htr _)))

/-- **The transport of the canonical routing is the canonical routing** (Section 15): along a word
reaching `k` from `i`, the transport of the canonical routing with units at `k` is the canonical routing with units at
`i`, for every word and selection. -/
theorem tau_routeOf (B : List (Fin V.pieces)) (s : ℕ → Bool) :
    F.tau Lw _ _ ((F.F k).routeOf B s).1 = ((F.F i).routeOf B s).1 :=
  tauRel_routeUnits hF htr B (selFin B s) _ _ (PhaseComp.routeOf_spec B s) (PhaseComp.routeOf_spec B s)

end TauRel

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
