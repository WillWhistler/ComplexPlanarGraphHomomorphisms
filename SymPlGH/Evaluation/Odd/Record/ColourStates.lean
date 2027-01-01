module

public import SymPlGH.Evaluation.Odd.Record.NeutralStates
public import SymPlGH.Evaluation.Odd.Record.PlacedCycle
public import SymPlGH.Algebra.SuperPoly.ColourPullback

@[expose] public section

attribute [local simp] Function.swap

/-!
# The states of a closed family as neutral tensors

Lemma 15.24 (the spanning list is chosen among the diagrams of the
realization), Lemma 15.24 and Theorem 15.20.

A family of states of the words (`ClosedStates`) containing zero and the empty unit and closed under
structural maps (routings, curls), tensor products and the contraction of a tail with a state gives the
axioms of `NeutralData` (`neutralDataIn`): the tensors of its states reindexed along letter-preserving
bijections (`stateSetIn`). Its tensors contain the zero tensor on every class sequence (`zero_mem_stateSetIn`)
and are closed under the parity signs on any set of positions (`posSign_mem_stateSetIn`, the curls on
those positions, `posCurl`), the two inputs of the colour pullback (`NeutralData.pullback`). All actual
states form such a family (`closedStates_univ`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx SiteMatrix WordSiteIdx siteParity sgn)
open SymPlGH.Algebra.SuperPoly
open scoped BigOperators

namespace VerificationData
open VerShared (RouteValid getD_ordOf get_append_finCongr length_append_nil ordOf routeValid_eFun siteCls sitePar)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "S" => pieceSites V.spin V.parity

/-- **The curl is structural.** -/
theorem isStructural_curl (a : Fin V.pieces) : V.IsStructural (NMor.curl V a) := by
  have hcomul : V.IsStructural (NMor.comul V a) := IsStructural.adj (IsStructural.mul a)
  have hcoev : V.IsStructural (NMor.coev V a) := IsStructural.comp hcomul (IsStructural.unit a)
  have hev : V.IsStructural (NMor.ev V a) :=
    IsStructural.comp (IsStructural.adj (IsStructural.unit a)) (IsStructural.mul a)
  exact IsStructural.comp (IsStructural.comp (IsStructural.tensor (IsStructural.id _) hev)
      (IsStructural.tensor (IsStructural.symm a a) (IsStructural.id _)))
      (IsStructural.tensor (IsStructural.id _) hcoev)

/-- The parity map of a word is structural. -/
theorem isStructural_parityMap (T : Finset (Fin V.pieces)) :
    ∀ U : List (Fin V.pieces), V.IsStructural (parityMap (V := V) T U)
  | [] => IsStructural.id _
  | a :: U => by
    refine IsStructural.tensor ?_ (isStructural_parityMap T U)
    by_cases ha : a ∈ T
    · simp only [ha, ↓reduceIte]; exact isStructural_curl a
    · simp only [ha, ↓reduceIte]; exact IsStructural.id _

/-! ## Closed families of states -/

variable (V) in
/-- **A closed family of states** (Lemma 15.17 read on a family of diagrams): it contains zero and the
empty unit and is closed under structural maps, tensor products and the contraction of a tail with a
state. -/
structure ClosedStates (Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U))) :
    Prop where
  zero_mem : ∀ U, (0 : R.OMap (R.jflat V.base []) (R.jflat V.base U)) ∈ Fam U
  unit_mem : (NMor.id V []).1 ∈ Fam []
  comp_mem : ∀ {U W : List (Fin V.pieces)} {φ : V.NMor U W} {f : V.NMor [] U}, V.IsStructural φ →
    f.1 ∈ Fam U → (φ.comp f).1 ∈ Fam W
  tensor_mem : ∀ {U U' : List (Fin V.pieces)} {f : V.NMor [] U} {g : V.NMor [] U'}, f.1 ∈ Fam U →
    g.1 ∈ Fam U' → (f.tensor g).1 ∈ Fam (U ++ U')
  contract_mem : ∀ {A B : List (Fin V.pieces)} {f : V.NMor [] (A ++ B)} {g : V.NMor [] B},
    f.1 ∈ Fam (A ++ B) → g.1 ∈ Fam B → (contractState f g).1 ∈ Fam (A ++ [])

variable (Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))

variable (V) in
/-- **The tensors of the states of a family**, reindexed along letter-preserving bijections. -/
def stateSetIn : Set (Factor (Fin V.pieces) V.SiteVar) :=
  {F | ∃ (U : List (Fin V.pieces)) (f : V.NMor [] U), f.1 ∈ Fam U ∧ F.Reidx sitePar (stFactor f)}

/-- The state set of the family lies in the state set. -/
theorem stateSetIn_subset : V.stateSetIn Fam ⊆ V.stateSet := by
  rintro F ⟨U, f, -, h⟩
  exact ⟨U, f, h⟩

/-- The factor of a state of the family lies in the state set. -/
theorem stFactor_mem_in {U : List (Fin V.pieces)} {f : V.NMor [] U} (hf : f.1 ∈ Fam U) :
    stFactor f ∈ V.stateSetIn Fam :=
  ⟨U, f, hf, Factor.Reidx.refl _⟩

/-- A routing of a state along a letter-preserving bijection by a structural map. -/
theorem exists_route_structural {E U : List (Fin V.pieces)} (f : V.NMor [] E)
    (e : Fin E.length ≃ Fin U.length) (hlet : ∀ a, E.get a = U.get (e a)) :
    ∃ φ : V.NMor E U, V.IsStructural φ ∧ stVec (φ.comp f) = permVecE sitePar e (stVec f) := by
  have hnd : (ordOf e).Nodup := by
    refine List.nodup_ofFn.mpr fun i j h => e.symm.injective (Fin.ext h)
  have hlen : (ordOf e).length = U.length := by simp [ordOf]
  have hv : RouteValid E U (fun p => (ordOf e).getD p 0) :=
    (routeValid_eFun e hlet).congr fun p hp => (getD_ordOf e p hp).symm
  obtain ⟨φ, hφ⟩ := routeMor_exists U E (ordOf e) hnd hlen hv
  obtain ⟨-, -, hc, hs⟩ := routeMor_spec U E (ordOf e) φ hnd hφ
  exact ⟨φ, hs, stVec_comp_of_conjBy e hlet (hc.congr fun p hp => getD_ordOf e p hp) f⟩

variable {Fam}

/-- Membership in the state set of the family. -/
theorem mem_stateSetIn_iff {n : ℕ} {col : Fin n → Fin V.pieces} {x : (Fin n → V.SiteVar) → ℂ} :
    (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ V.stateSetIn Fam ↔
      ∃ (U : List (Fin V.pieces)) (f : V.NMor [] U), f.1 ∈ Fam U ∧ ∃ e : Fin U.length ≃ Fin n,
        (∀ a, U.get a = col (e a)) ∧ x = permVecE sitePar e (stVec f) :=
  Iff.rfl

/-- The state set of a closed family is closed under contraction. -/
theorem contract_mem_stateSetIn (hF : V.ClosedStates Fam) {n m : ℕ} {col : Fin (n + m) → Fin V.pieces}
    {col₂ : Fin m → Fin V.pieces} {x : (Fin (n + m) → V.SiteVar) → ℂ} {y : (Fin m → V.SiteVar) → ℂ}
    (hx : (⟨n + m, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ V.stateSetIn Fam)
    (hy : (⟨m, col₂, y⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ V.stateSetIn Fam) :
    (⟨n, fun i => col (Fin.castAdd m i), contractVec x y⟩ : Factor (Fin V.pieces) V.SiteVar) ∈
      V.stateSetIn Fam := by
  have hsx := supp_of_mem (stateSetIn_subset Fam hx)
  have hsy := supp_of_mem (stateSetIn_subset Fam hy)
  obtain ⟨U, f, hfF, e, hc, hv⟩ := mem_stateSetIn_iff.mp hx
  obtain ⟨U₂, g, hgF, e₂, hc₂, hv₂⟩ := mem_stateSetIn_iff.mp hy
  obtain ⟨A, hA, hAget⟩ : ∃ A : List (Fin V.pieces), ∃ h : A.length = n,
      ∀ i, A.get i = col (Fin.castAdd m (Fin.cast h i)) :=
    ⟨List.ofFn fun i => col (Fin.castAdd m i), by simp, fun i => List.get_ofFn _ _⟩
  obtain ⟨B, hB, hBget⟩ : ∃ B : List (Fin V.pieces), ∃ h : B.length = m,
      ∀ j, B.get j = col₂ (Fin.cast h j) :=
    ⟨List.ofFn col₂, by simp, fun j => List.get_ofFn _ _⟩
  subst hA hB
  simp only [Fin.cast_eq_self] at hAget hBget
  refine mem_stateSetIn_iff.mpr ?_
  by_cases hcol : ∀ j, col (Fin.natAdd A.length j) = col₂ j
  · have hlet : ∀ a, U.get a = (A ++ B).get ((e.trans (finCongr List.length_append).symm) a) := by
      intro a
      rw [Equiv.trans_apply, get_append_finCongr, Equiv.apply_symm_apply, hc a]
      refine Fin.addCases (motive := fun k => col k = Fin.append A.get B.get k) (fun i => ?_)
        (fun j => ?_) (e a)
      · rw [Fin.append_left, hAget]
      · rw [Fin.append_right, hBget, hcol]
    obtain ⟨φ, hφs, hf'⟩ := exists_route_structural f _ hlet
    have hlet₂ : ∀ a, U₂.get a = B.get (e₂ a) := fun a => by rw [hBget, hc₂]
    obtain ⟨ψ, hψs, hg'⟩ := exists_route_structural g e₂ hlet₂
    refine ⟨A ++ [], contractState (φ.comp f) (ψ.comp g),
      hF.contract_mem (hF.comp_mem hφs hfF) (hF.comp_mem hψs hgF), finCongr (length_append_nil A),
      fun a => ?_, ?_⟩
    · rw [← hAget]
      simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
      exact List.getElem_append_left _
    · have he : (e.trans (finCongr List.length_append).symm).trans (finCongr List.length_append) = e := by
        ext a
        simp
      rw [← contract_stVec, hg', ← hv₂, hf', permVecE_trans, he, hv]
  · refine ⟨A, zeroState A, hF.zero_mem A, Equiv.refl _, fun a => hAget a, ?_⟩
    rw [permVecE_refl, stVec_zeroState]
    funext v
    show ∑ w, x (Fin.append v w) * star (y w) = 0
    refine Finset.sum_eq_zero fun w _ => ?_
    obtain ⟨j, hj⟩ := not_forall.mp hcol
    by_contra hne
    have h1 := congrFun (hsx _ (left_ne_zero_of_mul hne)) (Fin.natAdd A.length j)
    have h2 := congrFun (hsy _ (fun h => right_ne_zero_of_mul hne (by rw [h, star_zero]))) j
    simp only [Fin.append_right] at h1
    exact hj (h1.symm.trans h2)

variable (V) in
/-- **The states of a closed family as neutral tensors** over the matrix units of the sites. -/
def neutralDataIn (hF : V.ClosedStates Fam) : NeutralData (siteCls (V := V.toShared)) sitePar where
  St := V.stateSetIn Fam
  supp F hF' := supp_of_mem (n := F.len) (col := F.col) (x := F.vec) (stateSetIn_subset Fam hF')
  even F hF' := even_of_mem (n := F.len) (col := F.col) (x := F.vec) (stateSetIn_subset Fam hF')
  unit_mem := ⟨[], NMor.id V [], hF.unit_mem, unit_reidx⟩
  perm_mem := by
    intro n col x hF' σ
    obtain ⟨U, f, hf, e, hc, hv⟩ := mem_stateSetIn_iff.mp hF'
    refine mem_stateSetIn_iff.mpr ⟨U, f, hf, e.trans σ, fun a => ?_, ?_⟩
    · rw [hc a]
      simp
    · rw [hv, ← permVecE_perm, permVecE_trans]
  tensor_mem := by
    rintro F G ⟨U, f, hf, hFr⟩ ⟨U', g, hg, hGr⟩
    exact ⟨U ++ U', f.tensor g, hF.tensor_mem hf hg, (hFr.tensor hGr).trans (stFactor_tensor f g)⟩
  contract_mem := fun hx hy => contract_mem_stateSetIn hF hx hy
  parity_mem := by
    intro n col x hF' T
    obtain ⟨U, f, hf, e, hc, hv⟩ := mem_stateSetIn_iff.mp hF'
    refine mem_stateSetIn_iff.mpr ⟨U, (parityMap T U).comp f,
      hF.comp_mem (isStructural_parityMap T U) hf, e, hc, ?_⟩
    rw [hv, stVec_parityMap, classParitySign_permVecE]

/-! ## The zero tensor and the parity signs on positions -/

/-- Zero lies in the state set of a closed family. -/
theorem zero_mem_stateSetIn (hF : V.ClosedStates Fam) (n : ℕ) (col : Fin n → Fin V.pieces) :
    (⟨n, col, 0⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ V.stateSetIn Fam := by
  refine mem_stateSetIn_iff.mpr ⟨List.ofFn col, zeroState _, hF.zero_mem _, finCongr (List.length_ofFn),
    fun a => ?_, ?_⟩
  · simp only [List.get_eq_getElem, List.getElem_ofFn]
    rfl
  · rw [stVec_zeroState, map_zero]

/-- **The curls on a set of positions** (given by a list of flags), the identity elsewhere. -/
def posCurl : List Bool → ∀ U : List (Fin V.pieces), V.NMor U U
  | _, [] => NMor.id V []
  | [], a :: U => (NMor.id V [a]).tensor (posCurl [] U)
  | b :: bs, a :: U => (if b then NMor.curl V a else NMor.id V [a]).tensor (posCurl bs U)

/-- The position curl is structural. -/
theorem isStructural_posCurl : ∀ (bs : List Bool) (U : List (Fin V.pieces)),
    V.IsStructural (posCurl (V := V) bs U)
  | _, [] => by rw [posCurl]; exact IsStructural.id _
  | [], a :: U => by
    rw [posCurl]; exact IsStructural.tensor (IsStructural.id _) (isStructural_posCurl [] U)
  | b :: bs, a :: U => by
    rw [posCurl]
    refine IsStructural.tensor ?_ (isStructural_posCurl bs U)
    cases b
    · exact IsStructural.id _
    · exact isStructural_curl a

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity
variable (Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))
variable {Fam}

/-- The parity of the matrix units of a coordinate on a set of positions. -/
def parPos : List Bool → ∀ {U : List (Fin V.pieces)}, WordSiteIdx S U → ZMod 2
  | _, [], _ => 0
  | [], _ :: _, z => parPos [] z.2
  | b :: bs, _ :: _, z => (if b then siteParity S z.1 else 0) + parPos bs z.2

end VerShared

namespace VerificationData
open VerShared (parPos)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity
variable (Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))
variable {Fam}

/-- The coordinates of the position curl are the diagonal matrix of the position signs. -/
theorem ω_posCurl : ∀ (bs : List Bool) (U : List (Fin V.pieces)), V.LiveWord U →
    (posCurl (V := V) bs U).ω = Matrix.diagonal fun z => sgn ℂ (parPos bs z)
  | _, [], _ => by
    rw [posCurl, NMor.ω_id [] (VerComp.liveWord_nil _)]
    ext z z'
    simp [parPos, sgn]
  | [], a :: U, hl => by
    have hla : V.Live a := hl a (by simp)
    have ih := ω_posCurl [] U fun p hp => hl p (by simp [hp])
    ext ⟨x, z⟩ ⟨x', z'⟩
    change ((NMor.id V [a]).tensor (posCurl [] U)).ω (x, z) (x', z') = _
    rw [NMor.ω_tensor, siteKron_cons_apply, ih]
    simp only [Matrix.diagonal_apply, Prod.mk.injEq, parPos, NMor.ω_id [a] (liveWord_single hla), Matrix.one_apply]
    split_ifs <;> simp_all
  | b :: bs, a :: U, hl => by
    have hla : V.Live a := hl a (by simp)
    have ih := ω_posCurl bs U fun p hp => hl p (by simp [hp])
    ext ⟨x, z⟩ ⟨x', z'⟩
    change ((if b then NMor.curl V a else NMor.id V [a]).tensor (posCurl bs U)).ω (x, z) (x', z') = _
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

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity
variable (Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))
variable {Fam}

/-- The position parity as a sum. -/
theorem parPos_eq : ∀ (bs : List Bool) {U : List (Fin V.pieces)} (z : WordSiteIdx S U),
    parPos bs z = ∑ i : Fin U.length, if bs.getD i false then sitePar (vOf z i) else 0
  | _, [], _ => by simp [parPos]
  | [], a :: U, z => by
    rw [parPos, parPos_eq [] z.2]
    change _ = ∑ i : Fin (U.length + 1), _
    rw [Fin.sum_univ_succ]
    simp
  | b :: bs, a :: U, z => by
    rw [parPos, parPos_eq bs z.2]
    change _ = ∑ i : Fin (U.length + 1), _
    rw [Fin.sum_univ_succ]
    congr 1

end VerShared

namespace VerificationData
open VerShared (parPos_eq sitePar tvec_eq_zero vOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity
variable (Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))
variable {Fam}

/-- **Curls on a set of positions multiply the tensor of a state by the parity sign there.** -/
theorem stVec_posCurl (bs : List Bool) {U : List (Fin V.pieces)} (f : V.NMor [] U) :
    stVec ((posCurl bs U).comp f) =
      posSign sitePar (Finset.univ.filter fun i : Fin U.length => bs.getD i false) (stVec f) := by
  by_cases hU : V.LiveWord U
  swap
  · rw [stVec_eq_zero_of_not_liveWord _ hU, stVec_eq_zero_of_not_liveWord f hU]
    funext v
    simp [posSign]
  funext v
  by_cases hv : ∃ z : WordSiteIdx S U, vOf z = v
  · obtain ⟨z, rfl⟩ := hv
    rw [stVec_vOf, NMor.ω_comp, ω_posCurl bs U hU, Matrix.diagonal_mul, posSign, stVec_vOf, parPos_eq,
      Finset.sum_filter, bitSign_eq_sgn]
  · rw [stVec, tvec_eq_zero _ hv, posSign, stVec, tvec_eq_zero _ hv, mul_zero]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity
variable (Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))
variable {Fam}

/-- The position sign of a permuted vector. -/
theorem posSign_permVecE {m n : ℕ} (e : Fin m ≃ Fin n) (T : Finset (Fin n)) (y : (Fin m → V.SiteVar) → ℂ) :
    posSign sitePar T (permVecE sitePar e y) =
      permVecE sitePar e (posSign sitePar (Finset.univ.filter fun a => e a ∈ T) y) := by
  funext v
  simp only [posSign, permVecE_apply]
  have h : ∑ i ∈ T, sitePar (v i) = ∑ a ∈ Finset.univ.filter (fun a => e a ∈ T), sitePar (v (e a)) := by
    rw [Finset.sum_filter, Equiv.sum_comp e (fun i => if i ∈ T then sitePar (v i) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h]
  ring

end VerShared

namespace VerificationData
open VerShared (posSign_permVecE sitePar)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity
variable (Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))
variable {Fam}

/-- The state set of a closed family is closed under position signs. -/
theorem posSign_mem_stateSetIn (hF : V.ClosedStates Fam) {n : ℕ} {col : Fin n → Fin V.pieces}
    {x : (Fin n → V.SiteVar) → ℂ}
    (hx : (⟨n, col, x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ V.stateSetIn Fam) (T : Finset (Fin n)) :
    (⟨n, col, posSign sitePar T x⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ V.stateSetIn Fam := by
  obtain ⟨U, f, hf, e, hc, hv⟩ := mem_stateSetIn_iff.mp hx
  set bs : List Bool := List.ofFn fun a : Fin U.length => decide (e a ∈ T)
  refine mem_stateSetIn_iff.mpr ⟨U, (posCurl bs U).comp f, hF.comp_mem (isStructural_posCurl bs U) hf,
    e, hc, ?_⟩
  rw [stVec_posCurl, hv, posSign_permVecE]
  congr 2
  ext a
  simp [bs, List.getD_eq_getElem?_getD]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
