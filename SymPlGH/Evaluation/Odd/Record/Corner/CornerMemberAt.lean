module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerJoinAt
public import SymPlGH.Evaluation.Odd.Record.PhaseWireAction

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of a node from the corners of its halves at the transported member

Lemma 15.24 (for consecutive intervals `I`, `J`, `D_(I J) ≤ D_I ⊗ D_J` as
operators on the physical word too; the joined state lies inside the tensor product of the two child bases),
Theorem 15.20 (a state hangs at the support reached at its left end), Lemma 15.17.

In a family of members of the phase calculation over an abstract action:

* `PhaseComp.unitWord_val`: the unit state of a word at a member is the unit state of the action cut by the member.
* `PhaseFamily.tau_isStructuralIn`, `PhaseFamily.tau_corner`: along a word reaching `k` from `i`, the transport of a
  structural map on pieces read at both members is the same structural map at `i`, with the same reading; so the
  transport of a corner state at `k` of a word read at both members is an actual state at `i` with the reading of the
  class average (the corner state is a rational combination of structural states, Lemma 15.24).
* `PhaseFamily.act_tensor_unitWord`, `PhaseFamily.act_unitWord_tensor`: the gap law (Section 15) at the
  empty prefix and with nothing after the state: `x ⊗ u_W` acts as `x` followed by the readers of `W`, and
  `u_Lw ⊗ τ x` as the readers of `Lw` followed by `x` at the member reached.
* `PhaseFamily.juxt_corner_join`: at the member `i`, the corner `D₁` of the left half `A₁` of a node `A₁ ++ B₁` and
  the corner `D₂` of the right half at the member `j` reached at the right end of `A₁` juxtapose to the state
  `y = D₁ ⊗ τ D₂` of `A₁ ++ B₁` at `i`, which reads as the average over the block group and acts on chain composites
  as `𝔇₁ ⋆ 𝔇₂`: in the neutral algebra `y = (D₁ ⊗ u)(u ⊗ τ D₂)`, the two factors act by the gap law, and their actions
  compose by the product law, the readers of `A₁` being absorbed by the action of `D₁` and those of `B₁` by the action
  of `D₂`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (siteKron)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

variable (laws)

/-- **Two cut tensor products of bimodule maps compose factorwise**: `(e (P ⊗ Θ₂)) ∘ (e (Θ₁ ⊗ Q)) =
e (P Θ₁ ⊗ Θ₂ Q)` for a central idempotent `e`. -/
theorem ocomp_ocut_otensor {e : R.Reg → L.K} (he : R.IsCentral e) (hee : R.prod e e = e)
    {u₁ u₂ : List (Fin R.letters)} (P Θ₁ : R.OMap u₁ u₁) (Θ₂ Q : R.OMap u₂ u₂)
    (hP : R.OBimod laws P) (hΘ₁ : R.OBimod laws Θ₁) (hΘ₂ : R.OBimod laws Θ₂) :
    ocomp laws (ocut R e (otensor laws P Θ₂)) (ocut R e (otensor laws Θ₁ Q)) =
      ocut R e (otensor laws (ocomp laws P Θ₁) (ocomp laws Θ₂ Q)) := by
  have hT := obimod_otensor hP hΘ₂
  rw [← ocut_ocomp, ocomp_ocut_right laws he _ _ hT.1 hT.2.1, ocut_ocut laws, hee,
    otensor_ocomp_obimod laws P Θ₂ Θ₁ Q hΘ₁ hΘ₂]

end RecordDatum

namespace PhaseAction

variable {V : VerShared R laws} (A : PhaseAction V)

/-- The action along an equality of words. -/
theorem act_ocast {U U' : List (Fin V.pieces)} (h : U = U') (s : R.OMap (A.nw []) (A.nw U)) :
    A.act U' (ocast R rfl (congrArg A.nw h) s) =
      ocast R (congrArg (List.map V.base) h) (congrArg (List.map V.base) h) (A.act U s) := by
  subst h
  rfl

end PhaseAction

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V}

/-- The empty word passes every element. -/
alias passes_nw_nil := SymPlGH.Evaluation.Odd.Record.PhaseWire.passes_nw_nil

/-- **The unit state of a word at a member is the unit state of the action cut by the member** (Lemma 15.16: the
unit state is the tensor product of the letter units). -/
theorem unitWord_val (hA : A.Laws) (C : PhaseComp A) :
    ∀ U : List (Fin V.pieces), (NMor.unitWord C U).1 = ocut R C.comp (A.unitState U)
  | [] => by
    show ocut R C.comp (A.projWord []) = ocut R C.comp (A.unitState [])
    rw [hA.projWord_nil, hA.unitState_nil]
  | a :: U => by
    have hb : R.OBimod laws (ocut R C.comp (A.unit a)) := C.actual_bimodule _ (C.unit_mem a)
    have h := hA.unitState_append [a] U
    rw [hA.unitState_single] at h
    show ocast R (A.nw_append [] []).symm (A.nw_append [a] U).symm
        (otensor laws (ocut R C.comp (A.unit a)) (NMor.unitWord C U).1) = ocut R C.comp (A.unitState ([a] ++ U))
    rw [h, unitWord_val hA C U, otensor_ocut_right laws C.comp_central (passes_nw_nil _) _ _ hb.2.1,
      otensor_ocut_left laws C.comp_central, ocut_ocut laws, C.comp_idem, ocut_ocast]

variable {C : PhaseComp A}

open VerShared (opCoords siteKron_opCoords idxParity) in
/-- **A state of the first half times a state of the second half** in the neutral algebra of a word of read pieces:
`(x ⊗ u)(u ⊗ y) = x ⊗ y`, checked in the fibre for an even second factor. -/
theorem wordProd_tensor_unitWord {A₁ B₁ : List (Fin V.pieces)} (hU : C.LiveWord (A₁ ++ B₁))
    (x : C.NMor [] A₁) (y : C.NMor [] B₁)
    {X : Matrix (WordIdx V.spin A₁) (WordIdx V.spin A₁) ℂ} {Y : Matrix (WordIdx V.spin B₁) (WordIdx V.spin B₁) ℂ}
    (hx : x.ω = opCoords A₁ X) (hy : y.ω = opCoords B₁ Y)
    (hY : ∀ r c, Y r c ≠ 0 → idxParity r = idxParity c) :
    wordProd (x.tensor (NMor.unitWord C B₁)) ((NMor.unitWord C A₁).tensor y) = x.tensor y := by
  have hAi : C.LiveWord A₁ := LiveWord.left hU
  have hBi : C.LiveWord B₁ := LiveWord.right hU
  have h1 : ∀ {W : List (Fin V.pieces)} (r c : WordIdx V.spin W),
      (1 : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ) r c ≠ 0 → idxParity r = idxParity c := by
    intro W r c h
    by_cases hrc : r = c
    · rw [hrc]
    · exact absurd (Matrix.one_apply_ne hrc) h
  have hp : (x.tensor (NMor.unitWord C B₁)).ω = opCoords (A₁ ++ B₁)
      ((Matrix.kroneckerMap (· * ·) X 1).submatrix (appendEquiv V.spin A₁ B₁) (appendEquiv V.spin A₁ B₁)) := by
    rw [NMor.ω_tensor, hx, NMor.ω_unitWord_eq B₁ hBi, siteKron_opCoords A₁ B₁ _ _ h1]
  have hq : ((NMor.unitWord C A₁).tensor y).ω = opCoords (A₁ ++ B₁)
      ((Matrix.kroneckerMap (· * ·) 1 Y).submatrix (appendEquiv V.spin A₁ B₁) (appendEquiv V.spin A₁ B₁)) := by
    rw [NMor.ω_tensor, hy, NMor.ω_unitWord_eq A₁ hAi, siteKron_opCoords A₁ B₁ _ _ hY]
  refine NMor.ω_injective ?_
  rw [ω_wordProd hU hp hq, NMor.ω_tensor, hx, hy, siteKron_opCoords A₁ B₁ _ _ hY, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end PhaseComp

namespace PhaseFamily

open VerShared (chainOn classAverageOp clsL clsR clsR_refines heven_of_opCoords opCoords)

variable {V : VerShared R laws} {A : PhaseAction V} {F : PhaseFamily A}

/-- **The transport of a structural map is the same structural map** (Section 15): along a word `Lw`
reaching `k` from `i`, for a structural map at `k` with every generator on pieces read at both members, its transport
is a structural map at `i` with the same generators and the same reading. -/
theorem tau_isStructuralIn (hF : F.Laws) {i k : F.ι} {Lw : List (Fin V.pieces)} (htr : F.trm i Lw = some k)
    {P : Fin V.pieces → Prop} (hP : ∀ p, P p → (F.F i).Live p ∧ (F.F k).Live p)
    {U W : List (Fin V.pieces)} {f : (F.F k).NMor U W} (hf : (F.F k).IsStructuralIn P f) :
    ∃ g : (F.F i).NMor U W, g.1 = F.tau Lw U W f.1 ∧ g.ω = f.ω ∧ (F.F i).IsStructuralIn P g := by
  induction hf with
  | id U hU =>
    refine ⟨PhaseComp.NMor.id (F.F i) U, (hF.tau_id i Lw k htr U).symm, ?_, PhaseComp.IsStructuralIn.id U hU⟩
    rw [PhaseComp.NMor.ω_id U fun p hp => (hP p (hU p hp)).1,
      PhaseComp.NMor.ω_id U fun p hp => (hP p (hU p hp)).2]
  | symm a c ha hc =>
    refine ⟨PhaseComp.NMor.symm (F.F i) a c, (hF.tau_symm i Lw k htr a c).symm, ?_,
      PhaseComp.IsStructuralIn.symm a c ha hc⟩
    rw [PhaseComp.NMor.ω_symm a c (hP a ha).1 (hP c hc).1, PhaseComp.NMor.ω_symm a c (hP a ha).2 (hP c hc).2]
  | unit a ha =>
    refine ⟨PhaseComp.NMor.unit (F.F i) a, (hF.tau_unit i Lw k htr a).symm, ?_,
      PhaseComp.IsStructuralIn.unit a ha⟩
    rw [PhaseComp.NMor.ω_unit a (hP a ha).1, PhaseComp.NMor.ω_unit a (hP a ha).2]
  | mul a ha =>
    refine ⟨PhaseComp.NMor.mul (F.F i) a, (hF.tau_mul i Lw k htr a).symm, ?_,
      PhaseComp.IsStructuralIn.mul a ha⟩
    rw [PhaseComp.NMor.ω_mul a (hP a ha).1, PhaseComp.NMor.ω_mul a (hP a ha).2]
  | @comp U₀ W₀ X₀ g f _ _ ihg ihf =>
    obtain ⟨g', hg1, hgω, hgs⟩ := ihg
    obtain ⟨f', hf1, hfω, hfs⟩ := ihf
    refine ⟨g'.comp f', ?_, ?_, PhaseComp.IsStructuralIn.comp hgs hfs⟩
    · show ocomp laws g'.1 f'.1 = F.tau Lw U₀ X₀ (ocomp laws g.1 f.1)
      rw [hg1, hf1, hF.tau_comp i Lw k htr f.1 g.1 f.2 g.2]
    · rw [PhaseComp.NMor.ω_comp, PhaseComp.NMor.ω_comp, hgω, hfω]
  | @tensor U₀ W₀ U₀' W₀' f g _ _ ihf ihg =>
    obtain ⟨f', hf1, hfω, hfs⟩ := ihf
    obtain ⟨g', hg1, hgω, hgs⟩ := ihg
    refine ⟨f'.tensor g', ?_, ?_, PhaseComp.IsStructuralIn.tensor hfs hgs⟩
    · show ocast R (A.nw_append U₀ U₀').symm (A.nw_append W₀ W₀').symm (otensor laws f'.1 g'.1) =
        F.tau Lw (U₀ ++ U₀') (W₀ ++ W₀')
          (ocast R (A.nw_append U₀ U₀').symm (A.nw_append W₀ W₀').symm (otensor laws f.1 g.1))
      rw [hf1, hg1, hF.tau_tensor i Lw k htr f.1 g.1 f.2 g.2]
    · rw [PhaseComp.NMor.ω_tensor, PhaseComp.NMor.ω_tensor, hfω, hgω]
  | @adj U₀ W₀ f _ ih =>
    obtain ⟨f', hf1, hfω, hfs⟩ := ih
    refine ⟨f'.adj, ?_, ?_, PhaseComp.IsStructuralIn.adj hfs⟩
    · show oadj laws f'.1 = F.tau Lw W₀ U₀ (oadj laws f.1)
      rw [hf1, hF.tau_adj i Lw k htr f.1 f.2]
    · rw [PhaseComp.NMor.ω_adj, PhaseComp.NMor.ω_adj, hfω]

/-- **The reading of a transported rational combination of structural maps** is the reading of the combination. -/
theorem omega_tau_zipSum (hF : F.Laws) {i k : F.ι} {Lw : List (Fin V.pieces)} (htr : F.trm i Lw = some k)
    {P : Fin V.pieces → Prop} (hP : ∀ p, P p → (F.F i).Live p ∧ (F.F k).Live p) {U W : List (Fin V.pieces)} :
    ∀ (ps : List ((F.F k).NMor U W)) (q : List ℚ), (∀ p ∈ ps, (F.F k).IsStructuralIn P p) →
      (F.F i).omega U W (cplx (F.tau Lw U W ((ps.zip q).map fun pq => (pq.2 : L.K) • pq.1.1).sum)) =
        (F.F k).omega U W (cplx ((ps.zip q).map fun pq => (pq.2 : L.K) • pq.1.1).sum)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | p :: ps, r :: q, hs => by
    obtain ⟨g, hg1, hgω, -⟩ := tau_isStructuralIn hF htr hP (hs p (by simp))
    have ih := omega_tau_zipSum hF htr hP ps q fun p' hp' => hs p' (List.mem_cons_of_mem _ hp')
    have hgω' : (F.F i).omega U W (cplx g.1) = (F.F k).omega U W (cplx p.1) := hgω
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, map_add, map_smul, cplx_add, cplx_smul]
    rw [ih, ← hg1, hgω']

/-- **The transport of a corner state** (Section 15): along a word `Lw` reaching `k` from `i`, for a
word of pieces read at both members, the transport of a state at `k` reading as a class average is an actual state at
`i` with the same reading. -/
theorem tau_corner (hF : F.Laws) {i k : F.ι} {Lw : List (Fin V.pieces)} (htr : F.trm i Lw = some k)
    (U : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl)
    (hcls : ∀ a b, cls a = cls b → U.get a = U.get b) (hUi : (F.F i).LiveWord U) (hUk : (F.F k).LiveWord U)
    (D : (F.F k).NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    ∃ y : (F.F i).NMor [] U, y.1 = F.tau Lw [] U D.1 ∧ y.ω = D.ω := by
  obtain ⟨D', hD'ω, ps, q, hs, hD'⟩ := PhaseComp.cornerFacts' (C := F.F k) U Cl cls hcls hUk
  have hDD' : D = D' := PhaseComp.NMor.ω_injective (hD.trans hD'ω.symm)
  refine ⟨⟨F.tau Lw [] U D.1, hF.tau_mem i Lw k htr [] U D.1 D.2⟩, rfl, ?_⟩
  show (F.F i).omega [] U (cplx (F.tau Lw [] U D.1)) = (F.F k).omega [] U (cplx D.1)
  rw [hDD', hD']
  exact omega_tau_zipSum hF htr (fun p hp => ⟨hUi p hp, hUk p hp⟩) ps q hs

/-- **The action of a state followed by unit states** (the gap law at the empty prefix, Lemma 15.17): at a member, the
action of `x ⊗ u_W` is the action of `x` followed by the readers of `W`, cut by the member. -/
theorem act_tensor_unitWord (hA : A.Laws) (hF : F.Laws) (i : F.ι) {M : List (Fin V.pieces)}
    (x : (F.F i).NMor [] M) (W : List (Fin V.pieces)) :
    A.act (M ++ W) (x.tensor (PhaseComp.NMor.unitWord (F.F i) W)).1 =
      ocut R (F.F i).comp (ocast R (List.map_append ..).symm (List.map_append ..).symm
        (otensor laws (A.act M x.1) (readerWord laws V.reader W))) := by
  have hxb : R.OBimod laws x.1 := (F.F i).actual_bimodule x.1 x.2
  have hst : (x.tensor (PhaseComp.NMor.unitWord (F.F i) W)).1 =
      ocut R (F.F i).comp (A.placeMid [] M W x.1) := by
    show ocast R (A.nw_append [] []).symm (A.nw_append M W).symm
        (otensor laws x.1 (PhaseComp.NMor.unitWord (F.F i) W).1) = _
    rw [PhaseComp.unitWord_val hA, otensor_ocut_right laws (F.F i).comp_central (PhaseComp.passes_nw_nil _) _ _
      hxb.2.1]
    unfold PhaseAction.placeMid
    rw [hA.unitState_nil, otensor_ocast_left, oid_nil_otensor laws _ hxb.1, otensor_ocast_left, ocast_ocast,
      ocut_ocast]
  have hg := hF.act_gap i [] i (hF.trm_nil i) M W x.1 x.2
  rw [hF.tau_nil] at hg
  have hB : R.OBimod laws (A.act M x.1) := hA.obimod_act M x.1 hxb
  rw [hst, hA.act_ocut _ (F.F i).comp_central]
  refine hg.trans ?_
  unfold VerShared.readersAround
  rw [show readerWord laws V.reader [] = oid laws [] from rfl, oid_nil_otensor laws _ hB.1]

/-- **The action of a transported state after unit states** (the gap law with nothing after the state, Lemma 15.17 and
Theorem 15.20): along a word `Lw` reaching `k` from `i`, the action at `i` of `u_Lw ⊗ y`, `y` the transport of a
state `x`
at `k`, is the readers of `Lw` followed by the action of `x` at `k`, cut by `i`. -/
theorem act_unitWord_tensor (hA : A.Laws) (hF : F.Laws) {i k : F.ι} {Lw : List (Fin V.pieces)}
    (htr : F.trm i Lw = some k) {M : List (Fin V.pieces)} (x : R.OMap (A.nw []) (A.nw M))
    (hx : x ∈ (F.F k).actual [] M) (y : (F.F i).NMor [] M) (hy : y.1 = F.tau Lw [] M x) :
    A.act (Lw ++ M) ((PhaseComp.NMor.unitWord (F.F i) Lw).tensor y).1 =
      ocut R (F.F i).comp (ocast R (List.map_append ..).symm (List.map_append ..).symm
        (otensor laws (readerWord laws V.reader Lw) (A.act M x))) := by
  have hst : ((PhaseComp.NMor.unitWord (F.F i) Lw).tensor y).1 =
      ocut R (F.F i).comp (ocast R rfl (congrArg A.nw (List.append_nil (Lw ++ M))) (A.placeMid Lw M [] y.1)) := by
    show ocast R (A.nw_append [] []).symm (A.nw_append Lw M).symm
        (otensor laws (PhaseComp.NMor.unitWord (F.F i) Lw).1 y.1) = _
    rw [PhaseComp.unitWord_val hA, otensor_ocut_left laws (F.F i).comp_central]
    unfold PhaseAction.placeMid
    rw [hA.unitState_nil, otensor_ocast_right, otensor_oid_nil laws _ (leftLinear_otensor laws _ _), ocast_ocast,
      ocast_ocast, ocast_ocast, ocut_ocast]
  have hg := hF.act_gap i Lw k htr M [] x hx
  rw [← hy] at hg
  rw [hst, hA.act_ocut _ (F.F i).comp_central, A.act_ocast (List.append_nil (Lw ++ M)), ocut_ocast, hg]
  unfold VerShared.readersAround
  rw [show readerWord laws V.reader [] = oid laws [] from rfl,
    otensor_oid_nil laws _ (leftLinear_otensor laws _ _), ocast_ocast, ocut_ocast, ocut_ocast, ocast_ocast]

/-- **The juxtaposed corners of the halves of a node** (Section 15): at the member `i`,
for the corner `D₁` of `A₁` and the corner `D₂` of `B₁` at the member `j` reached at the right end of `A₁`, the word
`A₁ ++ B₁` read at `i` and `B₁` read at `j`, a state of `A₁ ++ B₁` at `i` reads as the average over the block group and
acts on chain composites as `𝔇₁ ⋆ 𝔇₂`. -/
theorem juxt_corner_join (hA : A.Laws) (hF : F.Laws) (hAL : ∀ i, (F.F i).ActionLaws) (i j : F.ι)
    (A₁ B₁ : List (Fin V.pieces)) (htr : F.trm i A₁ = some j) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin (A₁ ++ B₁).length → Cl) (hcls : ∀ a b, cls a = cls b → (A₁ ++ B₁).get a = (A₁ ++ B₁).get b)
    (hU : (F.F i).LiveWord (A₁ ++ B₁)) (hBj : (F.F j).LiveWord B₁)
    (D₁ : (F.F i).NMor [] A₁) (hD₁ : D₁.ω = opCoords A₁ (V.classAverageOp A₁ (clsL A₁ B₁ cls)))
    (D₂ : (F.F j).NMor [] B₁) (hD₂ : D₂.ω = opCoords B₁ (V.classAverageOp B₁ (clsR A₁ B₁ cls))) :
    ∃ y : (F.F i).NMor [] (A₁ ++ B₁),
      y.ω = opCoords (A₁ ++ B₁) (VerShared.blockAverageOp (V := V) A₁ B₁ cls) ∧
      ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
        PhaseComp.stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ =
          chainOn A₁ B₁ (PhaseComp.stateMat A₁ D₁ * X₁) (PhaseComp.stateMat B₁ D₂ * X₂) := by
  have hBi : (F.F i).LiveWord B₁ := PhaseComp.LiveWord.right hU
  obtain ⟨y₂, hy₂1, hy₂ω⟩ :=
    tau_corner hF htr B₁ (clsR A₁ B₁ cls) (clsR_refines A₁ B₁ cls hcls) hBi hBj D₂ hD₂
  have hD₂' : y₂.ω = opCoords B₁ (V.classAverageOp B₁ (clsR A₁ B₁ cls)) := hy₂ω.trans hD₂
  refine ⟨D₁.tensor y₂, PhaseComp.ω_tensor_corners A₁ B₁ cls hcls D₁ y₂ hD₁ hD₂', fun X₁ X₂ h₁ _ => ?_⟩
  have hprod := PhaseComp.wordProd_tensor_unitWord hU D₁ y₂ hD₁ hD₂'
    (heven_of_opCoords B₁ _ (hD₂' ▸ PhaseComp.NMor.siteEven_ω y₂))
  have e1 := act_tensor_unitWord hA hF i D₁ B₁
  have e2 := act_unitWord_tensor hA hF htr D₂.1 D₂.2 y₂ hy₂1
  have hD₁b : R.OBimod laws D₁.1 := (F.F i).actual_bimodule D₁.1 D₁.2
  have hD₂b : R.OBimod laws D₂.1 := (F.F j).actual_bimodule D₂.1 D₂.2
  have hT₁ : R.OBimod laws (A.act A₁ D₁.1) := hA.obimod_act A₁ D₁.1 hD₁b
  have hT₂ : R.OBimod laws (A.act B₁ D₂.1) := hA.obimod_act B₁ D₂.1 hD₂b
  have hcut₁ : ocut R (F.F i).comp (A.act A₁ D₁.1) = A.act A₁ D₁.1 := by
    rw [← hA.act_ocut _ (F.F i).comp_central, (F.F i).actual_cut [] A₁ D₁.1 D₁.2]
  have hact : A.act (A₁ ++ B₁) (D₁.tensor y₂).1 = ocast R (List.map_append ..).symm (List.map_append ..).symm
      (otensor laws (A.act A₁ D₁.1) (A.act B₁ D₂.1)) := by
    rw [← hprod, (hAL i).act_wordProd, e1, e2, ocut_ocast, ocut_ocast, ← ocast_ocomp,
      ocomp_ocut_otensor laws (F.F i).comp_central (F.F i).comp_idem _ _ _ _ hT₁ (V.obimod_readerWord A₁)
        (V.obimod_readerWord B₁),
      (hAL i).act_readerWord A₁ D₁, hA.readerWord_act B₁ D₂.1 hD₂b, ← otensor_ocut_left laws (F.F i).comp_central,
      hcut₁]
  change atUnit (R.regAlgebra laws) (A.act (A₁ ++ B₁) (D₁.tensor y₂).1) * chainOn A₁ B₁ X₁ X₂ = _
  have h : HEq (A.act (A₁ ++ B₁) (D₁.tensor y₂).1) (otensor laws (A.act A₁ D₁.1) (A.act B₁ D₂.1)) := by
    rw [hact]
    exact heq_ocast _ _ _
  rw [atUnit_heq (V.mapAppend A₁ B₁) (V.mapAppend A₁ B₁) h, Matrix.submatrix_mul_equiv,
    atUnit_otensor_chainComp _ _ hT₁ hT₂ X₁ X₂ h₁]

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
