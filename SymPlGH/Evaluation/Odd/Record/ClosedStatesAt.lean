module

public import SymPlGH.Evaluation.Odd.Record.StateTensorsAt
public import SymPlGH.Evaluation.Odd.Record.ColourStates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The states of a closed family at a member as neutral tensors

Lemma 15.24 (the spanning list is chosen among the diagrams of the
realization), Lemma 15.24 and Theorem 15.20.

At a member `C` of the phase calculation over an abstract action, a family of states of the words (`ClosedStates`)
containing zero and the empty unit and closed under structural maps (routings, curls), tensor products and the
contraction of a tail with a state gives the axioms of `NeutralData` (`neutralDataIn`): the zero tensors and the
tensors of its states on words of read pieces, reindexed along letter-preserving bijections (`stateSetIn`). Its
tensors contain the zero tensor on every class sequence (`zero_mem_stateSetIn`) and are closed under the parity signs
on any set of positions (`posSign_mem_stateSetIn`, the curls on those positions, `posCurl`), the two inputs of the
colour pullback (`NeutralData.pullback`). All actual states form such a family (`closedStates_univ`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx SiteMatrix WordSiteIdx siteParity sgn)
open SymPlGH.Algebra.SuperPoly
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (bitSign_eq_sgn siteKron_cons_apply)
open VerShared (SiteVar siteCls sitePar RouteValid ordOf routeValid_eFun getD_ordOf parPos parPos_eq posSign_permVecE
  length_append_nil get_append_finCongr vOf tvec_eq_zero)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

local notation "S" => pieceSites V.spin V.parity

/-- **The curl is structural.** -/
theorem isStructural_curl (a : Fin V.pieces) : C.IsStructural (NMor.curl C a) := by
  have hcomul : C.IsStructural (NMor.comul C a) := IsStructural.adj (IsStructural.mul a)
  have hcoev : C.IsStructural (NMor.coev C a) := IsStructural.comp hcomul (IsStructural.unit a)
  have hev : C.IsStructural (NMor.ev C a) :=
    IsStructural.comp (IsStructural.adj (IsStructural.unit a)) (IsStructural.mul a)
  exact IsStructural.comp (IsStructural.comp (IsStructural.tensor (IsStructural.id _) hev)
      (IsStructural.tensor (IsStructural.symm a a) (IsStructural.id _)))
      (IsStructural.tensor (IsStructural.id _) hcoev)

/-- The parity map of a word is structural. -/
theorem isStructural_parityMap (T : Finset (Fin V.pieces)) :
    ∀ U : List (Fin V.pieces), C.IsStructural (parityMap (C := C) T U)
  | [] => IsStructural.id _
  | a :: U => by
    refine IsStructural.tensor ?_ (isStructural_parityMap T U)
    by_cases ha : a ∈ T
    · simp only [ha, ↓reduceIte]; exact isStructural_curl a
    · simp only [ha, ↓reduceIte]; exact IsStructural.id _

/-! ## Closed families of states -/

variable (C) in
/-- **A closed family of states** at the member (Lemma 15.17 read on a family of diagrams): it contains zero and the
empty unit and is closed under structural maps, tensor products and the contraction of a tail with a
state. -/
structure ClosedStates (Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (A.nw []) (A.nw U))) : Prop where
  zero_mem : ∀ U, (0 : R.OMap (A.nw []) (A.nw U)) ∈ Fam U
  unit_mem : (NMor.id C []).1 ∈ Fam []
  comp_mem : ∀ {U W : List (Fin V.pieces)} {φ : C.NMor U W} {f : C.NMor [] U}, C.IsStructural φ →
    f.1 ∈ Fam U → (φ.comp f).1 ∈ Fam W
  tensor_mem : ∀ {U U' : List (Fin V.pieces)} {f : C.NMor [] U} {g : C.NMor [] U'}, f.1 ∈ Fam U →
    g.1 ∈ Fam U' → (f.tensor g).1 ∈ Fam (U ++ U')
  contract_mem : ∀ {A₁ B₁ : List (Fin V.pieces)} {f : C.NMor [] (A₁ ++ B₁)} {g : C.NMor [] B₁},
    f.1 ∈ Fam (A₁ ++ B₁) → g.1 ∈ Fam B₁ → (contractState f g).1 ∈ Fam (A₁ ++ [])

variable (Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (A.nw []) (A.nw U)))

variable (C) in
/-- **The tensors of the states of a family** on words of read pieces, reindexed along letter-preserving bijections,
and the zero tensors. -/
def stateSetIn : Set (Factor (Fin V.pieces) V.SiteVar) :=
  {F | F.vec = 0 ∨ ∃ (U : List (Fin V.pieces)) (f : C.NMor [] U), C.LiveWord U ∧ f.1 ∈ Fam U ∧
    F.Reidx sitePar (stFactor f)}

/-- The factor of a state of the family lies in the state set. -/
theorem stFactor_mem_in {U : List (Fin V.pieces)} (hU : C.LiveWord U) {f : C.NMor [] U} (hf : f.1 ∈ Fam U) :
    stFactor f ∈ C.stateSetIn Fam :=
  Or.inr ⟨U, f, hU, hf, Factor.Reidx.refl _⟩

/-- A routing of a state of a word of read pieces along a letter-preserving bijection by a structural map. -/
theorem exists_route_structural {E U : List (Fin V.pieces)} (hE : C.LiveWord E) (f : C.NMor [] E)
    (e : Fin E.length ≃ Fin U.length) (hlet : ∀ a, E.get a = U.get (e a)) :
    ∃ φ : C.NMor E U, C.IsStructural φ ∧ stVec (φ.comp f) = permVecE sitePar e (stVec f) := by
  have hnd : (ordOf e).Nodup := by
    refine List.nodup_ofFn.mpr fun i j h => e.symm.injective (Fin.ext h)
  have hlen : (ordOf e).length = U.length := by simp [ordOf]
  have hv : RouteValid E U (fun p => (ordOf e).getD p 0) :=
    (routeValid_eFun e hlet).congr fun p hp => (getD_ordOf e p hp).symm
  obtain ⟨φ, hφ⟩ := routeMor_exists (C := C) U E (ordOf e) hnd hlen hv
  obtain ⟨-, -, hc, hs⟩ := routeMor_spec U E (ordOf e) φ hnd hφ
  exact ⟨φ, hs, stVec_comp_of_conjBy hE e hlet (hc.congr fun p hp => getD_ordOf e p hp) f⟩

variable {Fam}

/-- Membership in the state set of the family. -/
theorem mem_stateSetIn_iff {n : ℕ} {col : Fin n → Fin V.pieces} {x : (Fin n → V.SiteVar) → ℂ} :
    (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ C.stateSetIn Fam ↔
      x = 0 ∨ ∃ (U : List (Fin V.pieces)) (f : C.NMor [] U), C.LiveWord U ∧ f.1 ∈ Fam U ∧
        ∃ e : Fin U.length ≃ Fin n, (∀ a, U.get a = col (e a)) ∧ x = permVecE sitePar e (stVec f) :=
  Iff.rfl

/-- The tensors of a family are supported on their letters. -/
theorem supp_of_mem_in {n : ℕ} {col : Fin n → Fin V.pieces} {x : (Fin n → V.SiteVar) → ℂ}
    (hF : (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ C.stateSetIn Fam) : Supported siteCls col x := by
  rcases hF with h0 | ⟨U, f, -, -, hr⟩
  · change x = 0 at h0
    subst h0
    intro v hv
    exact absurd rfl hv
  · exact supp_of_reidx f hr

/-- The tensors of a family are even. -/
theorem even_of_mem_in {n : ℕ} {col : Fin n → Fin V.pieces} {x : (Fin n → V.SiteVar) → ℂ}
    (hF : (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ C.stateSetIn Fam) :
    (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar).Even siteCls sitePar := by
  rcases hF with h0 | ⟨U, f, -, -, hr⟩
  · change x = 0 at h0
    subst h0
    intro v hv
    exact absurd rfl hv
  · exact even_of_reidx f hr

/-- The state set of a closed family is closed under contraction. -/
theorem contract_mem_stateSetIn (hF : C.ClosedStates Fam) {n m : ℕ} {col : Fin (n + m) → Fin V.pieces}
    {col₂ : Fin m → Fin V.pieces} {x : (Fin (n + m) → V.SiteVar) → ℂ} {y : (Fin m → V.SiteVar) → ℂ}
    (hx : (⟨n + m, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ C.stateSetIn Fam)
    (hy : (⟨m, col₂, y⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ C.stateSetIn Fam) :
    (⟨n, fun i => col (Fin.castAdd m i), contractVec x y⟩ : Factor (Fin V.pieces) V.SiteVar) ∈
      C.stateSetIn Fam := by
  have hsx := supp_of_mem_in hx
  have hsy := supp_of_mem_in hy
  rcases mem_stateSetIn_iff.mp hx with rfl | ⟨U, f, hU, hfF, e, hc, hv⟩
  · refine mem_stateSetIn_iff.mpr (Or.inl ?_)
    funext v
    simp [contractVec]
  rcases mem_stateSetIn_iff.mp hy with rfl | ⟨U₂, g, hU₂, hgF, e₂, hc₂, hv₂⟩
  · refine mem_stateSetIn_iff.mpr (Or.inl ?_)
    funext v
    simp [contractVec]
  have hcolL : ∀ k, C.Live (col k) := fun k => by
    have h := hc (e.symm k)
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    exact hU _ (by simp)
  obtain ⟨A₁, hA, hAget⟩ : ∃ A₁ : List (Fin V.pieces), ∃ h : A₁.length = n,
      ∀ i, A₁.get i = col (Fin.castAdd m (Fin.cast h i)) :=
    ⟨List.ofFn fun i => col (Fin.castAdd m i), by simp, fun i => List.get_ofFn _ _⟩
  obtain ⟨B₁, hB, hBget⟩ : ∃ B₁ : List (Fin V.pieces), ∃ h : B₁.length = m,
      ∀ j, B₁.get j = col₂ (Fin.cast h j) :=
    ⟨List.ofFn col₂, by simp, fun j => List.get_ofFn _ _⟩
  subst hA hB
  simp only [Fin.cast_eq_self] at hAget hBget
  have hA₁ : C.LiveWord A₁ := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have h1 : A₁.get ⟨i, hi⟩ = col (Fin.castAdd B₁.length ⟨i, hi⟩) := hAget ⟨i, hi⟩
    rw [List.get_eq_getElem] at h1
    rw [h1]
    exact hcolL _
  by_cases hcol : ∀ j, col (Fin.natAdd A₁.length j) = col₂ j
  · have hlet : ∀ a, U.get a = (A₁ ++ B₁).get ((e.trans (finCongr List.length_append).symm) a) := by
      intro a
      rw [Equiv.trans_apply, get_append_finCongr, Equiv.apply_symm_apply, hc a]
      refine Fin.addCases (motive := fun k => col k = Fin.append A₁.get B₁.get k) (fun i => ?_)
        (fun j => ?_) (e a)
      · rw [Fin.append_left, hAget]
      · rw [Fin.append_right, hBget, hcol]
    obtain ⟨φ, hφs, hf'⟩ := exists_route_structural hU f _ hlet
    have hlet₂ : ∀ a, U₂.get a = B₁.get (e₂ a) := fun a => by rw [hBget, hc₂]
    obtain ⟨ψ, hψs, hg'⟩ := exists_route_structural hU₂ g e₂ hlet₂
    refine mem_stateSetIn_iff.mpr (Or.inr ⟨A₁ ++ [], contractState (φ.comp f) (ψ.comp g),
      LiveWord.append hA₁ C.liveWord_nil, hF.contract_mem (hF.comp_mem hφs hfF) (hF.comp_mem hψs hgF),
      finCongr (length_append_nil A₁), fun a => ?_, ?_⟩)
    · rw [← hAget]
      simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
      exact List.getElem_append_left _
    · have he : (e.trans (finCongr List.length_append).symm).trans (finCongr List.length_append) = e := by
        ext a
        simp
      rw [← contract_stVec hA₁, hg', ← hv₂, hf', permVecE_trans, he, hv]
  · refine mem_stateSetIn_iff.mpr (Or.inl ?_)
    funext v
    show ∑ w, x (Fin.append v w) * star (y w) = 0
    refine Finset.sum_eq_zero fun w _ => ?_
    obtain ⟨j, hj⟩ := not_forall.mp hcol
    by_contra hne
    have h1 := congrFun (hsx _ (left_ne_zero_of_mul hne)) (Fin.natAdd A₁.length j)
    have h2 := congrFun (hsy _ (fun h => right_ne_zero_of_mul hne (by rw [h, star_zero]))) j
    simp only [Fin.append_right] at h1
    exact hj (h1.symm.trans h2)

variable (C) in
/-- **The states of a closed family as neutral tensors** over the matrix units of the sites. -/
def neutralDataIn (hF : C.ClosedStates Fam) : NeutralData (siteCls (V := V)) sitePar where
  St := C.stateSetIn Fam
  supp F hF' := supp_of_mem_in (n := F.len) (col := F.col) (x := F.vec) hF'
  even F hF' := even_of_mem_in (n := F.len) (col := F.col) (x := F.vec) hF'
  unit_mem := Or.inr ⟨[], NMor.id C [], C.liveWord_nil, hF.unit_mem, unit_reidx⟩
  perm_mem := by
    intro n col x hF' σ
    rcases mem_stateSetIn_iff.mp hF' with rfl | ⟨U, f, hU, hf, e, hc, hv⟩
    · exact mem_stateSetIn_iff.mpr (Or.inl (map_zero _))
    refine mem_stateSetIn_iff.mpr (Or.inr ⟨U, f, hU, hf, e.trans σ, fun a => ?_, ?_⟩)
    · rw [hc a]
      simp
    · rw [hv, ← permVecE_perm, permVecE_trans]
  tensor_mem := by
    rintro F G hF' hG'
    rcases hF' with h0 | ⟨U, f, hU, hf, hFr⟩
    · refine Or.inl ?_
      change tensorVec F.vec G.vec = 0
      rw [h0]
      funext u
      simp [tensorVec]
    rcases hG' with h0 | ⟨U', g, hU', hg, hGr⟩
    · refine Or.inl ?_
      change tensorVec F.vec G.vec = 0
      rw [h0]
      funext u
      simp [tensorVec]
    exact Or.inr ⟨U ++ U', f.tensor g, LiveWord.append hU hU', hF.tensor_mem hf hg,
      (hFr.tensor hGr).trans (stFactor_tensor f g)⟩
  contract_mem := fun hx hy => contract_mem_stateSetIn hF hx hy
  parity_mem := by
    intro n col x hF' T
    rcases mem_stateSetIn_iff.mp hF' with rfl | ⟨U, f, hU, hf, e, hc, hv⟩
    · refine mem_stateSetIn_iff.mpr (Or.inl ?_)
      funext v
      simp [classParitySign]
    refine mem_stateSetIn_iff.mpr (Or.inr ⟨U, (parityMap T U).comp f, hU,
      hF.comp_mem (isStructural_parityMap T U) hf, e, hc, ?_⟩)
    rw [hv, stVec_parityMap T hU, classParitySign_permVecE]

/-! ## The zero tensor and the parity signs on positions -/

/-- Zero lies in the state set. -/
theorem zero_mem_stateSetIn (n : ℕ) (col : Fin n → Fin V.pieces) :
    (⟨n, col, 0⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ C.stateSetIn Fam :=
  mem_stateSetIn_iff.mpr (Or.inl rfl)

/-- **The curls on a set of positions** (given by a list of flags) at the member, the identity elsewhere. -/
def posCurl : List Bool → ∀ U : List (Fin V.pieces), C.NMor U U
  | _, [] => NMor.id C []
  | [], a :: U => (NMor.id C [a]).tensor (posCurl [] U)
  | b :: bs, a :: U => (if b then NMor.curl C a else NMor.id C [a]).tensor (posCurl bs U)

/-- The position curl is structural. -/
theorem isStructural_posCurl : ∀ (bs : List Bool) (U : List (Fin V.pieces)),
    C.IsStructural (posCurl (C := C) bs U)
  | _, [] => by rw [posCurl]; exact IsStructural.id _
  | [], a :: U => by
    rw [posCurl]; exact IsStructural.tensor (IsStructural.id _) (isStructural_posCurl [] U)
  | b :: bs, a :: U => by
    rw [posCurl]
    refine IsStructural.tensor ?_ (isStructural_posCurl bs U)
    cases b
    · exact IsStructural.id _
    · exact isStructural_curl a

/-- The coordinates of the position curl are the diagonal matrix of the position signs. -/
theorem ω_posCurl : ∀ (bs : List Bool) (U : List (Fin V.pieces)), C.LiveWord U →
    (posCurl (C := C) bs U).ω = Matrix.diagonal fun z => sgn ℂ (parPos bs z)
  | _, [], _ => by
    rw [posCurl, NMor.ω_id [] C.liveWord_nil]
    ext z z'
    simp [parPos, sgn]
  | [], a :: U, hl => by
    have hla : C.Live a := hl a (by simp)
    have ih := ω_posCurl [] U fun p hp => hl p (by simp [hp])
    ext ⟨x, z⟩ ⟨x', z'⟩
    change ((NMor.id C [a]).tensor (posCurl [] U)).ω (x, z) (x', z') = _
    rw [NMor.ω_tensor, siteKron_cons_apply, ih]
    simp only [Matrix.diagonal_apply, Prod.mk.injEq, parPos, NMor.ω_id [a] (liveWord_single hla), Matrix.one_apply]
    split_ifs <;> simp_all
  | b :: bs, a :: U, hl => by
    have hla : C.Live a := hl a (by simp)
    have ih := ω_posCurl bs U fun p hp => hl p (by simp [hp])
    ext ⟨x, z⟩ ⟨x', z'⟩
    change ((if b then NMor.curl C a else NMor.id C [a]).tensor (posCurl bs U)).ω (x, z) (x', z') = _
    rw [NMor.ω_tensor, siteKron_cons_apply, ih]
    simp only [Matrix.diagonal_apply, Prod.mk.injEq, parPos]
    cases b
    · simp only [Bool.false_eq_true, ite_false, NMor.ω_id [a] (liveWord_single hla), Matrix.one_apply,
        Prod.mk.injEq, and_true, zero_add]
      split_ifs <;> simp_all
    · simp only [ite_true, NMor.ω_curl a hla, Overlap.parityOp, Matrix.diagonal_apply, Prod.mk.injEq,
        and_true, Overlap.wordParity, add_zero]
      rw [sgn_add]
      split_ifs <;> simp_all

/-- **Curls on a set of positions multiply the tensor of a state by the parity sign there**, on a word of read
pieces. -/
theorem stVec_posCurl (bs : List Bool) {U : List (Fin V.pieces)} (hU : C.LiveWord U) (f : C.NMor [] U) :
    stVec ((posCurl bs U).comp f) =
      posSign sitePar (Finset.univ.filter fun i : Fin U.length => bs.getD i false) (stVec f) := by
  funext v
  by_cases hv : ∃ z : WordSiteIdx S U, vOf z = v
  · obtain ⟨z, rfl⟩ := hv
    rw [stVec_vOf, NMor.ω_comp, ω_posCurl bs U hU, Matrix.diagonal_mul, posSign, stVec_vOf, parPos_eq,
      Finset.sum_filter, bitSign_eq_sgn]
  · rw [stVec, tvec_eq_zero _ hv, posSign, stVec, tvec_eq_zero _ hv, mul_zero]

/-- The state set of a closed family is closed under position signs. -/
theorem posSign_mem_stateSetIn (hF : C.ClosedStates Fam) {n : ℕ} {col : Fin n → Fin V.pieces}
    {x : (Fin n → V.SiteVar) → ℂ}
    (hx : (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ C.stateSetIn Fam) (T : Finset (Fin n)) :
    (⟨n, col, posSign sitePar T x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ C.stateSetIn Fam := by
  rcases mem_stateSetIn_iff.mp hx with rfl | ⟨U, f, hU, hf, e, hc, hv⟩
  · refine mem_stateSetIn_iff.mpr (Or.inl ?_)
    funext v
    simp [posSign]
  set bs : List Bool := List.ofFn fun a : Fin U.length => decide (e a ∈ T)
  refine mem_stateSetIn_iff.mpr (Or.inr ⟨U, (posCurl bs U).comp f, hU,
    hF.comp_mem (isStructural_posCurl bs U) hf, e, hc, ?_⟩)
  rw [stVec_posCurl bs hU, hv, posSign_permVecE]
  congr 2
  ext a
  simp [bs, List.getD_eq_getElem?_getD]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
