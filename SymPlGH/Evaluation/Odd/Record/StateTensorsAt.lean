module

public import SymPlGH.Evaluation.Odd.Record.RouteTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tensors of the states at a member of the phase calculation

Lemma 15.24 (the neutral states as
elements of the free graded-commutative algebra on the matrix units of the sites), Lemma 15.17.

At a member `C` of the phase calculation over an abstract action, `PhaseComp.stVec f` is the tensor on the positions
of a state `f` of a word, the vector of its coordinates read as a tensor (`tvec`):

* `stVec_tensor`: the tensor of a tensor product of states is the tensor product of tensors;
* `stVec_parityMap`: on a word of read pieces, the curls on the letters of a set of pieces multiply by the class
  parity sign;
* `contractState_ω`, `contract_stVec`: the contraction of the tail of a state with a state;
* `sum_parZ_stVec`: the tensors of states are even;
* `stVec_comp_of_conjBy`, `exists_route_state`: on a word of read pieces, a map acting by the graded routing of a
  letter-preserving bijection of positions reindexes the tensors of states by the graded reindexing;
* `stFactor`, `unit_reidx`, `stFactor_tensor`, `supp_of_reidx`, `even_of_reidx`: the tensor of a state on the
  letters of its word; the unit and tensor products, and every reindexing of such a tensor is supported on its
  letters and even.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx SiteMatrix siteKron siteAdj WordSiteIdx siteAppendEquiv
  siteParity wordParity sgn)
open SymPlGH.Algebra.SuperPoly
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (bitSign_eq_sgn siteKron_cons_apply)
open VerShared (SiteVar siteCls sitePar vOf tvec tvec_vOf tvec_injective tvec_eq_zero exists_of_tvec_ne_zero exists_vOf
  vOf_fst sum_parZ sum_sitePar_vOf vOf_append parT parT_eq length_append_nil vOf_append_nil get_append_finCongr eFun
  exists_opCoords tvec_conj opCoords gradedRoute)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

local notation "S" => pieceSites V.spin V.parity

/-- **The tensor of a state** at the member. -/
def stVec {U : List (Fin V.pieces)} (f : C.NMor [] U) : (Fin U.length → V.SiteVar) → ℂ :=
  V.tvec U fun z => f.ω z ()

/-- The state vector at the site function of an index is the fibre of the state. -/
theorem stVec_vOf {U : List (Fin V.pieces)} (f : C.NMor [] U) (z : WordSiteIdx S U) :
    stVec f (vOf z) = f.ω z () :=
  tvec_vOf _ z

/-- The tensor of a state is supported on the letters of the word. -/
theorem stVec_supported {U : List (Fin V.pieces)} (f : C.NMor [] U) :
    Supported siteCls U.get (stVec f) := by
  intro v hv
  obtain ⟨z, rfl⟩ := exists_of_tvec_ne_zero hv
  rfl

/-- **The tensors of states are even.** -/
theorem sum_parZ_stVec {U : List (Fin V.pieces)} (f : C.NMor [] U) (v : Fin U.length → V.SiteVar)
    (hv : stVec f v ≠ 0) : ∑ c, parZ siteCls sitePar v c = 0 := by
  obtain ⟨z, rfl⟩ := exists_of_tvec_ne_zero hv
  rw [sum_parZ, sum_sitePar_vOf]
  rw [stVec_vOf] at hv
  have h := NMor.ω_even_entry f 1 z ()
  simp only [one_mul] at h
  have h0 : wordParity (w := ([] : List (Fin V.pieces))) S () = 0 := rfl
  rw [h0] at h
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (wordParity S z) with h1 | h1
  · exact h1
  · rw [h1] at h
    have hs0 : sgn ℂ (0 : ZMod 2) = 1 := by simp [sgn]
    have hs1 : sgn ℂ (1 : ZMod 2) = -1 := by simp [sgn]
    rw [hs0, hs1] at h
    exact absurd (by linear_combination h / 2) hv

/-- **The tensor of a tensor product of states** is the tensor product of their tensors. -/
theorem stVec_tensor {U U' : List (Fin V.pieces)} (f : C.NMor [] U) (g : C.NMor [] U') :
    stVec (C := C) (U := U ++ U') (f.tensor g) =
      fun w => tensorVec (stVec f) (stVec g) (fun i => w ((finCongr List.length_append).symm i)) := by
  funext w
  by_cases hw : ∃ z : WordSiteIdx S (U ++ U'), vOf z = w
  · obtain ⟨z, rfl⟩ := hw
    obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (siteAppendEquiv S U U').symm.surjective z
    rw [stVec_vOf, NMor.ω_tensor, vOf_append]
    simp only [tensorVec, Equiv.apply_symm_apply, Fin.append_left, Fin.append_right]
    rw [stVec_vOf, stVec_vOf]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply]
  · rw [stVec, tvec_eq_zero _ hw]
    symm
    by_contra hne
    simp only [tensorVec] at hne
    obtain ⟨z₁, hz₁⟩ := exists_of_tvec_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨z₂, hz₂⟩ := exists_of_tvec_ne_zero (right_ne_zero_of_mul hne)
    apply hw
    refine ⟨(siteAppendEquiv S U U').symm (z₁, z₂), ?_⟩
    rw [vOf_append]
    funext i
    refine Fin.addCases (motive := fun k => Fin.append (vOf z₁) (vOf z₂) k =
      w ((finCongr List.length_append).symm k)) (fun a => ?_) (fun b => ?_)
      (finCongr List.length_append i) |>.trans (by simp)
    · rw [Fin.append_left, hz₁]
    · rw [Fin.append_right, hz₂]

/-- **The curls on the letters of a set of pieces** at the member, the identity on the other letters. -/
def parityMap (T : Finset (Fin V.pieces)) : ∀ U : List (Fin V.pieces), C.NMor U U
  | [] => NMor.id C []
  | a :: U => (if a ∈ T then NMor.curl C a else NMor.id C [a]).tensor (parityMap T U)

/-- On a live word, the fibre of the parity map of `T` is the diagonal of the signs of the parities
    in `T`. -/
theorem ω_parityMap (T : Finset (Fin V.pieces)) : ∀ (U : List (Fin V.pieces)), C.LiveWord U →
    (parityMap (C := C) T U).ω = Matrix.diagonal fun z => sgn ℂ (parT T z)
  | [], _ => by
    rw [parityMap, NMor.ω_id [] C.liveWord_nil]
    ext z z'
    simp [parT, sgn]
  | a :: U, hlive => by
    have hla : C.Live a := hlive a (by simp)
    have ih := ω_parityMap T U fun p hp => hlive p (by simp [hp])
    ext ⟨x, z⟩ ⟨x', z'⟩
    change ((if a ∈ T then NMor.curl C a else NMor.id C [a]).tensor (parityMap T U)).ω (x, z) (x', z') = _
    rw [NMor.ω_tensor, siteKron_cons_apply, ih]
    simp only [Matrix.diagonal_apply, Prod.mk.injEq, parT]
    by_cases ha : a ∈ T
    · simp only [ha, ite_true, NMor.ω_curl a hla, Overlap.parityOp, Matrix.diagonal_apply, Prod.mk.injEq,
        and_true, wordParity, add_zero]
      rw [sgn_add]
      split_ifs <;> simp_all
    · simp only [ha, ite_false, NMor.ω_id [a] (liveWord_single hla), Matrix.one_apply, Prod.mk.injEq, and_true,
        zero_add]
      split_ifs <;> simp_all

/-- **Curls multiply the tensor of a state by the class parity sign**, on a word of read pieces. -/
theorem stVec_parityMap (T : Finset (Fin V.pieces)) {U : List (Fin V.pieces)} (hU : C.LiveWord U)
    (f : C.NMor [] U) : stVec ((parityMap T U).comp f) = classParitySign siteCls sitePar T (stVec f) := by
  funext v
  by_cases hv : ∃ z : WordSiteIdx S U, vOf z = v
  · obtain ⟨z, rfl⟩ := hv
    rw [stVec_vOf, NMor.ω_comp, ω_parityMap T U hU, Matrix.diagonal_mul, classParitySign, stVec_vOf,
      ← parT_eq, bitSign_eq_sgn]
  · rw [stVec, tvec_eq_zero _ hv, classParitySign, stVec, tvec_eq_zero _ hv, mul_zero]

/-- **The contraction of the tail of a state with a state** `(id ⊗ g*) f` at the member. -/
def contractState {A₁ B₁ : List (Fin V.pieces)} (f : C.NMor [] (A₁ ++ B₁)) (g : C.NMor [] B₁) :
    C.NMor [] (A₁ ++ []) :=
  ((NMor.id C A₁).tensor g.adj).comp f

/-- When the first word is live, the fibre of a contracted state is the sum over the contracted
    indices of the fibre of the first state times the conjugate fibre of the second. -/
theorem contractState_ω {A₁ B₁ : List (Fin V.pieces)} (hA : C.LiveWord A₁) (f : C.NMor [] (A₁ ++ B₁))
    (g : C.NMor [] B₁) (z₁ : WordSiteIdx S A₁) :
    (contractState f g).ω ((siteAppendEquiv S A₁ []).symm (z₁, ())) () =
      ∑ y₂ : WordSiteIdx S B₁, f.ω ((siteAppendEquiv S A₁ B₁).symm (z₁, y₂)) () * star (g.ω y₂ ()) := by
  rw [contractState, NMor.ω_comp, Matrix.mul_apply, NMor.ω_tensor, NMor.ω_id A₁ hA, NMor.ω_adj]
  rw [← (siteAppendEquiv S A₁ B₁).symm.sum_comp, Fintype.sum_prod_type]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
    siteAdj, Matrix.map_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single z₁]
  · simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [mul_comm]
    rfl
  · intro y₁ _ hy₁
    simp [Ne.symm hy₁]
  · simp

/-- **The tensor of a contraction of states** is the contraction of their tensors, on a word of read pieces. -/
theorem contract_stVec {A₁ B₁ : List (Fin V.pieces)} (hA : C.LiveWord A₁) (f : C.NMor [] (A₁ ++ B₁))
    (g : C.NMor [] B₁) :
    contractVec (permVecE sitePar (finCongr List.length_append) (stVec f)) (stVec g) =
      permVecE sitePar (finCongr (length_append_nil A₁)) (stVec (contractState f g)) := by
  funext v
  rw [permVecE_apply_of_strictMono (strictMono_finCongr _)]
  simp only [contractVec, permVecE_apply_of_strictMono (strictMono_finCongr _)]
  by_cases hv : ∃ z₁ : WordSiteIdx S A₁, vOf z₁ = v
  · obtain ⟨z₁, rfl⟩ := hv
    rw [← vOf_append_nil, stVec_vOf, contractState_ω hA]
    have hg : ∀ w, stVec g w = ∑ y₂ : WordSiteIdx S B₁, if vOf y₂ = w then g.ω y₂ () else 0 :=
      fun w => rfl
    simp only [hg, star_sum, apply_ite star, star_zero, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    rw [← vOf_append, stVec_vOf]
  · have hR : ¬ ∃ z : WordSiteIdx S (A₁ ++ []), vOf z = fun k =>
        v (finCongr (length_append_nil A₁) k) := by
      rintro ⟨z, hz⟩
      apply hv
      refine exists_vOf v fun i => ?_
      have h1 := congrFun hz ((finCongr (length_append_nil A₁)).symm i)
      simp only [Equiv.apply_symm_apply] at h1
      rw [← h1, vOf_fst]
      simp
    have h0 : stVec (contractState f g) (fun k => v (finCongr (length_append_nil A₁) k)) = 0 :=
      tvec_eq_zero _ hR
    rw [h0]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [stVec, tvec_eq_zero, zero_mul]
    rintro ⟨z, hz⟩
    apply hv
    refine exists_vOf v fun i => ?_
    have h1 := congrFun hz ((finCongr (List.length_append (as := A₁) (bs := B₁))).symm
      (Fin.castAdd B₁.length i))
    simp only [Equiv.apply_symm_apply, Fin.append_left] at h1
    rw [← h1, vOf_fst]
    have hi : i.val < A₁.length := i.isLt
    simp [List.getElem_append_left hi]

/-- **A map acting by the graded routing of a bijection reindexes the tensors of states** on a word of read
pieces. -/
theorem stVec_comp_of_conjBy {E U : List (Fin V.pieces)} (hE : C.LiveWord E) (e : Fin E.length ≃ Fin U.length)
    (hlet : ∀ a, E.get a = U.get (e a)) {φ : C.NMor E U} (hφ : ConjBy φ (eFun e)) (f : C.NMor [] E) :
    stVec (φ.comp f) = permVecE sitePar e (stVec f) := by
  obtain ⟨X, hX⟩ := exists_opCoords f.ω
  have h1 : (φ.comp f).ω = opCoords U (gradedRoute E U (eFun e) * X * (gradedRoute E U (eFun e))ᴴ) := by
    rw [NMor.ω_comp, hX, hφ hE X]
  unfold stVec
  rw [h1, hX]
  exact tvec_conj e hlet X

/-! ## The tensors of states as factors -/

/-- The tensor of a state on the letters of its word. -/
abbrev stFactor {U : List (Fin V.pieces)} (f : C.NMor [] U) : Factor (Fin V.pieces) V.SiteVar :=
  ⟨U.length, U.get, stVec f⟩

variable (C) in
/-- The zero state at the member. -/
def zeroState (U : List (Fin V.pieces)) : C.NMor [] U := ⟨0, (C.actual [] U).zero_mem⟩

/-- The vector of the zero state is zero. -/
theorem stVec_zeroState (U : List (Fin V.pieces)) : stVec (zeroState C U) = 0 := by
  have h : (fun z => (zeroState C U).ω z ()) = 0 := by
    funext z
    simp [zeroState, NMor.ω, cplx]
  unfold stVec
  rw [h, map_zero]

/-- The vector of the identity of the empty word is the constant one. -/
theorem stVec_id_nil : stVec (NMor.id C []) = fun _ => 1 := by
  funext v
  have hv : v = vOf (V := V) (U := []) () := funext fun i => i.elim0
  rw [hv, stVec_vOf, NMor.ω_id [] C.liveWord_nil, Matrix.one_apply_eq]

/-- The unit factor is a reindexing of the factor of the identity of the empty word. -/
theorem unit_reidx : (Factor.unit (Fin V.pieces) V.SiteVar).Reidx sitePar (stFactor (NMor.id C [])) := by
  refine ⟨Equiv.refl _, fun a => a.elim0, ?_⟩
  show (fun _ => (1 : ℂ)) = permVecE sitePar (Equiv.refl (Fin 0)) (stVec (NMor.id C []))
  rw [permVecE_refl, stVec_id_nil]
  rfl

/-- The tensor product of the factors of two states is a reindexing of the factor of their tensor
product. -/
theorem stFactor_tensor {U U' : List (Fin V.pieces)} (f : C.NMor [] U) (g : C.NMor [] U') :
    ((stFactor f).tensor (stFactor g)).Reidx sitePar (stFactor (C := C) (U := U ++ U') (f.tensor g)) := by
  refine ⟨finCongr List.length_append, fun a => get_append_finCongr U U' a, ?_⟩
  show tensorVec (stVec f) (stVec g) =
    permVecE sitePar (finCongr List.length_append) (stVec (C := C) (U := U ++ U') (f.tensor g))
  funext u
  rw [permVecE_apply_of_strictMono (strictMono_finCongr _), stVec_tensor]
  simp only [Equiv.apply_symm_apply]

/-- A reindexing of the tensor of a state is supported on its letters. -/
theorem supp_of_reidx {n : ℕ} {col : Fin n → Fin V.pieces} {x : (Fin n → V.SiteVar) → ℂ}
    {U : List (Fin V.pieces)} (f : C.NMor [] U)
    (hF : (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar).Reidx sitePar (stFactor f)) :
    Supported siteCls col x := by
  obtain ⟨e, hc, hv⟩ := hF
  replace hc : ∀ a, U.get a = col (e a) := hc
  replace hv : x = permVecE sitePar e (stVec f) := hv
  have h := supported_permVecE (p := sitePar) (stVec_supported f) e
  have hcol : (fun i => U.get (e.symm i)) = col := funext fun i => by
    rw [hc (e.symm i), Equiv.apply_symm_apply]
  rw [hcol, ← hv] at h
  exact h

/-- **A reindexing of the tensor of a state is even.** -/
theorem even_of_reidx {n : ℕ} {col : Fin n → Fin V.pieces} {x : (Fin n → V.SiteVar) → ℂ}
    {U : List (Fin V.pieces)} (f : C.NMor [] U)
    (hF : (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar).Reidx sitePar (stFactor f)) :
    (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar).Even siteCls sitePar := by
  obtain ⟨e, -, hv⟩ := hF
  replace hv : x = permVecE sitePar e (stVec f) := hv
  intro v hv'
  change x v ≠ 0 at hv'
  rw [hv, permVecE_apply] at hv'
  have h := sum_parZ_stVec f _ (right_ne_zero_of_mul hv')
  rwa [Finset.sum_congr rfl fun c _ => parZ_comp_equiv e v c] at h

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
