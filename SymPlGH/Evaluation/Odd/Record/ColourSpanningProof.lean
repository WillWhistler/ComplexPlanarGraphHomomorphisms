module

public import SymPlGH.Evaluation.Odd.Record.ColourFactors
public import SymPlGH.Evaluation.Odd.Record.PlacementRanksFn
public import SymPlGH.Evaluation.Odd.Record.ColourSpanning
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAverageFacts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The spanning family at a class alphabet inside a closed family of states

See Section 15.

For a finite class alphabet `C` over the pieces (`letterOf`) and a closed family of states `Fam`
(`ClosedStates`): the states of `Fam` as neutral tensors (`neutralDataIn`) pulled back to the colours
`C` (`NeutralData.pullback`, each class with its own copy of its letter algebra) have a finite spanning
list (`exists_spanning_generators`); its members are coloured states of `Fam` (`exists_cgen`). For a
corner state `f = D f D` of `Fam` at a class map `cls` over the letters (`D` the average over the
class-even permutations of `cls`), the lift of the tensor of `f` along `cls` is invariant under the
class-even permutations, hence a combination of placed exponent products (`mem_span_placedSet`), i.e.
of the lifts of the routings of exponent products along colour-preserving bijections
(`placedSet_subsetC`); reading at the tags of `cls`, the tensor of `f` is a combination of the tensors of
these routings. Cut by `D`, a routing is the cut of the canonical placement of its coset
(`cut_routedC`, the class-even group of `cls` absorbing the routing), and the complex relation descends
to the record field (`mem_span_of_ω_mem_span`). This is `exists_spanningForIn`; at the realized domain
of an algebraic realization it is `colourSpanningIn`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx SiteMatrix WordSiteIdx sgn)
open SymPlGH.Algebra.SuperPoly
open scoped BigOperators

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## Corner operators of a class map -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (ClassEven classEven_inv)

/-- **The class-even graded place permutations of a class map fix a corner operator.** -/
theorem conj_cornerC {C : Type} [DecidableEq C] {U : List (Fin V.pieces)} (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) {σ : Perm (Fin U.length)} (hσ : ClassEven cls σ)
    {X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ}
    (hX : X = V.classAverageOp U cls * X * V.classAverageOp U cls) :
    V.permOp U σ * X * (V.permOp U σ)ᴴ = X := by
  have hl := letters_of_classEven U cls hcls hσ
  have hmem : σ ∈ V.classPerms U cls := (mem_classPerms U cls σ).mpr hσ
  have hmem' : σ⁻¹ ∈ V.classPerms U cls := (mem_classPerms U cls σ⁻¹).mpr (classEven_inv cls hσ)
  rw [permOp_conjTranspose U σ hl, hX]
  rw [show V.permOp U σ * (V.classAverageOp U cls * X * V.classAverageOp U cls) * V.permOp U σ⁻¹ =
    (V.permOp U σ * V.classAverageOp U cls) * X * (V.classAverageOp U cls * V.permOp U σ⁻¹) by
      simp only [Matrix.mul_assoc]]
  rw [permOp_mul_classAverageOp U cls hcls hmem, classAverageOp_mul_permOp U cls hcls hmem']

end VerShared

namespace VerificationData
open VerShared (RouteValid classAverageOp classAverageOp_mul_permOp classPerms conj_cornerC cutLin eFun eFun_val
  exists_opCoords gradedRoute gradedRoute_congr gradedRoute_mul letters_of_classEven mem_classPerms opCoords
  opCoords_injective ordOf permOp permOp_conjTranspose permOp_eq_gradedRoute permOp_mul_classAverageOp reidx_lift
  routeValid_eFun sitePar tvec tvec_conj tvec_injective)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

section Colours

variable {C : Type} [Fintype C] [LinearOrder C] {letterOf : C → Fin V.pieces}

/-- **The cut of a colour-preserving routing is the cut of the canonical placement of its coset.** -/
theorem cut_routedC {U : List (Fin V.pieces)} (cls : Fin U.length → C)
    (hcls : ∀ i, letterOf (cls i) = U.get i) (gs : List (V.ColouredGen C letterOf))
    (D : V.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {ψ : V.NMor [] U}
    (hψ : ψ ∈ routedSetC gs U cls) :
    ∃ m, (∃ n b, (∀ j, n j ≤ U.length) ∧ canonicalPlacement V U cls gs (n, b) = some m) ∧
      (V.cornerCut D ψ).ω = (V.cornerCut D m).ω := by
  classical
  have hcls' : ∀ i j, cls i = cls j → U.get i = U.get j := fun i j h => by rw [← hcls, h, hcls]
  obtain ⟨ks, hlen, hks, e, φ, hcol, hφ, rfl⟩ := hψ
  obtain ⟨n, rfl⟩ : ∃ n : Fin gs.length → ℕ, List.ofFn n = ks :=
    ⟨fun j => ks.get (Fin.cast hlen.symm j), by
      conv_rhs => rw [← List.ofFn_get ks]
      exact (List.ofFn_congr hlen ks.get).symm⟩
  have hEW : (expColours gs (List.ofFn n)).length = (expWord gs (List.ofFn n)).length := length_expColours gs (List.ofFn n)
  have hgetE : ∀ a : Fin (expWord gs (List.ofFn n)).length, (expColours gs (List.ofFn n)).get (Fin.cast hEW.symm a) = cls (e a) := hcol
  have hcount : ∀ c, (expColours gs (List.ofFn n)).count c = classCount cls c := by
    intro c
    rw [count_eq_card, classCount_eq_card, ← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr (((finCongr hEW).trans e).subtypeEquiv fun a => ?_)
    have := hgetE (finCongr hEW a)
    simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] at this
    simp only [Equiv.trans_apply, finCongr_apply]
    rw [this]
  have hUE : U.length = (expColours gs (List.ofFn n)).length := by rw [hEW]; exact (eq_of_finEquiv e).symm
  set π' : Fin U.length ≃ Fin (expColours gs (List.ofFn n)).length := e.symm.trans (finCongr hEW.symm)
  have hπ : ∀ i, (expColours gs (List.ofFn n)).get (π' i) = cls i := fun i => by
    have := hgetE (e.symm i)
    simpa [π'] using this
  obtain ⟨b, hκ'⟩ := classEven_cosetF hcount hUE π' hπ
  set sbE := placeEquivF hcount hUE b
  set sb : Fin U.length ≃ Fin (expWord gs (List.ofFn n)).length := sbE.trans (finCongr hEW)
  have hletb : ∀ a, (expWord gs (List.ofFn n)).get a = U.get (sb.symm a) := fun a => by
    rw [← letterOf_expColours gs (List.ofFn n) a, ← hcls]
    congr 1
    have h1 := get_placeEquivF hcount hUE b (sb.symm a)
    have h2 : sbE (sb.symm a) = Fin.cast hEW.symm a := by
      simp [sb]
    rw [h2] at h1
    exact h1
  obtain ⟨φb, hφb, hcb⟩ := exists_routeMor sb.symm hletb
  set κ : Perm (Fin U.length) := e.symm.trans sb.symm
  have hκ : ClassEven cls κ := by
    have hk : κ = π'.trans sbE.symm := by
      ext i
      simp [κ, π', sb]
    rw [hk]
    exact hκ'
  refine ⟨φb.comp (expState V gs (List.ofFn n)), ⟨n, b, fun j => hks _ (List.mem_ofFn.mpr ⟨j, rfl⟩), ?_⟩, ?_⟩
  · simp only [canonicalPlacement]
    rw [iteTrue _ _ hcount]
    have hord : (List.ofFn fun i => nthIndexOf (expColours gs (List.ofFn n)) (cls i) (swappedRank cls b i)) =
        ordOf sb.symm := by
      simp only [ordOf, Equiv.symm_symm]
      rfl
    rw [hord, hφb]
    rfl
  · obtain ⟨X₀, hX₀⟩ := exists_opCoords (expState V gs (List.ofFn n)).ω
    have hσ : ClassEven cls κ⁻¹ := classEven_inv cls hκ
    have hlσ := letters_of_classEven U cls hcls' hσ
    have hvσ : RouteValid U U (eFun (κ⁻¹ : Perm (Fin U.length))) :=
      routeValid_eFun (κ⁻¹ : Perm (Fin U.length)) fun a => by
        have := hlσ (κ⁻¹ a)
        rw [show κ⁻¹⁻¹ (κ⁻¹ a) = a by simp] at this
        exact this
    have hvb : RouteValid (expWord gs (List.ofFn n)) U (eFun sb.symm) := routeValid_eFun sb.symm hletb
    -- the corner lives on a word of live pieces, and so does the routed word
    have hlE : V.LiveWord (expWord gs (List.ofFn n)) := hvb.liveWord_src (liveWord_of_corner hcls' hD)
    have hG : gradedRoute (expWord gs (List.ofFn n)) U (eFun e) = V.permOp U κ⁻¹ * gradedRoute (expWord gs (List.ofFn n)) U (eFun sb.symm) := by
      rw [permOp_eq_gradedRoute U κ⁻¹ hlσ]
      rw [gradedRoute_congr U U (f' := eFun (κ⁻¹ : Perm (Fin U.length)))
        (fun p hp => by rw [eFun_val (κ⁻¹ : Perm (Fin U.length)) ⟨p, hp⟩]; simp only [hp, dite_true]; rfl)]
      rw [gradedRoute_mul hvb hvσ]
      refine gradedRoute_congr (expWord gs (List.ofFn n)) U fun p hp => ?_
      rw [eFun_val (κ⁻¹ : Perm (Fin U.length)) ⟨p, hp⟩, eFun_val e ⟨p, hp⟩]
      have : ((κ⁻¹ : Perm (Fin U.length)).symm ⟨p, hp⟩) = κ ⟨p, hp⟩ := rfl
      rw [this, eFun_val sb.symm (κ ⟨p, hp⟩)]
      simp [κ]
    have h1 : (φ.comp (expState V gs (List.ofFn n))).ω = opCoords U (gradedRoute (expWord gs (List.ofFn n)) U (eFun e) * X₀ *
        (gradedRoute (expWord gs (List.ofFn n)) U (eFun e))ᴴ) := by rw [NMor.ω_comp, hX₀, hφ hlE X₀]
    have h2 : (φb.comp (expState V gs (List.ofFn n))).ω = opCoords U (gradedRoute (expWord gs (List.ofFn n)) U (eFun sb.symm) * X₀ *
        (gradedRoute (expWord gs (List.ofFn n)) U (eFun sb.symm))ᴴ) := by rw [NMor.ω_comp, hX₀, hcb hlE X₀]
    rw [cornerCut, cornerCut, ω_wordProd (ω_wordProd hD h1) hD, ω_wordProd (ω_wordProd hD h2) hD]
    apply congrArg (opCoords U)
    have hmem : κ⁻¹ ∈ V.classPerms U cls := (mem_classPerms U cls κ⁻¹).mpr hσ
    have hmem' : κ⁻¹⁻¹ ∈ V.classPerms U cls := (mem_classPerms U cls κ⁻¹⁻¹).mpr (classEven_inv cls hσ)
    rw [hG, Matrix.conjTranspose_mul, permOp_conjTranspose U κ⁻¹ hlσ]
    simp only [← Matrix.mul_assoc]
    rw [classAverageOp_mul_permOp U cls hcls' hmem]
    simp only [Matrix.mul_assoc]
    rw [permOp_mul_classAverageOp U cls hcls' hmem']


/-! ## The spanning list of a closed family at a class alphabet -/

variable {Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U))}

/-- Reading the colours of the list of a function gives the function. -/
theorem cgetL_ofFn {n : ℕ} (c : Fin n → C) (h : (List.ofFn c).length = n) : cgetL (List.ofFn c) h = c := by
  funext a
  simp [cgetL]

/-- **A neutral tensor on colours of a closed family is a coloured state of the family.** -/
theorem exists_cgen (hF : V.ClosedStates Fam) {F : Factor C (C × V.SiteVar)}
    (hF' : F ∈ ((V.neutralDataIn hF).pullback letterOf (zero_mem_stateSetIn hF)
      (fun hx S => posSign_mem_stateSetIn hF hx S)).St) :
    ∃ g : V.ColouredGen C letterOf, g.state.1 ∈ Fam g.word ∧ F.Reidx (tagPar sitePar) (genFactor g) := by
  obtain ⟨n, col', x'⟩ := F
  obtain ⟨x, hx, rfl⟩ := hF'
  obtain ⟨U, f, hf, e, hc, hv⟩ := mem_stateSetIn_iff.mp hx
  refine ⟨⟨U, fun a => col' (e a), fun a => (hc a).symm, f⟩, hf, ?_⟩
  have h := reidx_lift (F := ⟨n, fun i => letterOf (col' i), x⟩) (G := stFactor f) e hv col'
    (fun a => col' (e a)) (fun _ => rfl)
  unfold genFactor cF
  rw [cgetL_ofFn]
  exact h

/-- A pointwise relation between factors and coloured generators. -/
theorem forall₂_cgen {P : Factor C (C × V.SiteVar) → Prop} (cg : ∀ F, P F → V.ColouredGen C letterOf)
    (hcg : ∀ F (h : P F), F.Reidx (tagPar sitePar) (genFactor (cg F h))) :
    ∀ (l : List (Factor C (C × V.SiteVar))) (h : ∀ F ∈ l, P F),
      List.Forall₂ (Factor.Reidx (tagPar sitePar)) l ((l.pmap cg h).map genFactor)
  | [], _ => List.Forall₂.nil
  | F :: l, _ => List.Forall₂.cons (hcg F _) (forall₂_cgen cg hcg l _)

/-- **The spanning list of a closed family at a class alphabet** (Section 15),
for a linear order on the classes. -/
theorem exists_spanningForIn_ord (letterOf : C → Fin V.pieces) (hF : V.ClosedStates Fam) :
    ∃ gens : List (V.ColouredGen C letterOf), (∀ g ∈ gens, g.state.1 ∈ Fam g.word) ∧
      ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → C), (∀ i, letterOf (cls i) = U.get i) →
        ∀ D f : V.NMor [] U, D.ω = opCoords U (V.classAverageOp U cls) → V.cornerCut D f = f →
          f.1 ∈ Fam U →
            f.1 ∈ Submodule.span L.K ((fun m : V.NMor [] U => (V.cornerCut D m).1) ''
              {m | ∃ n b, (∀ j, n j ≤ U.length) ∧ canonicalPlacement V U cls gens (n, b) = some m}) := by
  classical
  set D₀ := V.neutralDataIn hF
  set D' := D₀.pullback letterOf (zero_mem_stateSetIn hF) (fun hx S => posSign_mem_stateSetIn hF hx S)
  obtain ⟨gensF, hgensF, hspan⟩ := D'.exists_spanning_generators
  have hcg : ∀ F, F ∈ D'.St → ∃ g : V.ColouredGen C letterOf, g.state.1 ∈ Fam g.word ∧
      F.Reidx (tagPar sitePar) (genFactor g) := fun F hF' => exists_cgen hF hF'
  choose cg hcgF hcgR using hcg
  have hmemSt : ∀ F ∈ gensF, F ∈ D'.St := fun F hF' => (hgensF F hF').1
  set gens := gensF.pmap cg hmemSt
  refine ⟨gens, fun g hg => ?_, ?_⟩
  · obtain ⟨F, hF', rfl⟩ := List.mem_pmap.mp hg
    exact hcgF F _
  intro U cls hcls D f hD hf hfF
  have hcls' : ∀ i j, cls i = cls j → U.get i = U.get j := fun i j h => by rw [← hcls, h, hcls]
  set P := V.classAverageOp U cls
  obtain ⟨X, hX⟩ := exists_opCoords f.ω
  have hXP : X = P * X * P := by
    apply opCoords_injective U
    rw [← hX]
    conv_lhs => rw [← hf]
    rw [cornerCut, ω_wordProd (ω_wordProd hD hX) hD]
  -- invariance of the tensor under the class-even permutations
  have hinv0 : ∀ σ, ClassEven cls σ → permVec sitePar σ (stVec f) = stVec f := by
    intro σ hσ
    have hl := letters_of_classEven U cls hcls' hσ
    have hlet : ∀ a, U.get a = U.get (σ a) := fun a => by
      have := hl (σ a)
      rw [show σ⁻¹ (σ a) = a by simp] at this
      exact this
    have hP : V.permOp U σ = gradedRoute U U (eFun (σ : Perm (Fin U.length))) :=
      permOp_eq_gradedRoute U σ hl
    have h := tvec_conj (σ : Perm (Fin U.length)) hlet X
    rw [← hP, conj_cornerC cls hcls' hσ hXP] at h
    rw [← permVecE_perm]
    unfold stVec
    rw [hX]
    exact h.symm
  -- the lift of the tensor along the classes
  have hSt : (⟨U.length, fun i => letterOf (cls i), stVec f⟩ : Factor (Fin V.pieces) V.SiteVar) ∈ D₀.St := by
    have hc : (fun i => letterOf (cls i)) = U.get := funext hcls
    rw [hc]
    exact stFactor_mem_in Fam hfF
  have hN : liftVec cls (stVec f) ∈ D'.N cls := D'.mem_N_of_mem ⟨stVec f, hSt, rfl⟩
  have hinv : ∀ σ, ClassEvenG cls σ → permVec (tagPar sitePar) σ (liftVec cls (stVec f)) =
      liftVec cls (stVec f) := by
    intro σ hσ
    rw [liftVec_permVec]
    have hc : (fun i => cls (σ⁻¹ i)) = cls := funext fun i => by
      have := hσ.1 (σ⁻¹ i)
      simpa using this.symm
    rw [hc, hinv0 σ hσ]
  have hs : ∀ g ∈ gensF, g.Supp (Prod.fst : C × V.SiteVar → C) := fun g hg => D'.supp g (hmemSt g hg)
  have h1 := mem_span_placedSet D' gensF hs hspan hN hinv
  have h2 : liftVec cls (stVec f) ∈ Submodule.span ℂ
      ((fun ψ : V.NMor [] U => liftVec cls (stVec ψ)) '' routedSetC gens U cls) :=
    Submodule.span_mono ((placedSet_mono (forall₂_cgen cg hcgR gensF hmemSt) _ _).trans
      (placedSet_subsetC gens U cls hcls)) h1
  -- reading at the tags of the classes
  have h2' : stVec f ∈ Submodule.span ℂ (stVec '' routedSetC gens U cls) := by
    have := Submodule.mem_map_of_mem (f := unliftVec cls) h2
    rw [Submodule.map_span, Set.image_image, unliftVec_liftVec] at this
    simpa only [unliftVec_liftVec] using this
  -- from tensors to readings
  let Ωc : SiteMatrix ℂ (pieceSites V.spin V.parity) [] U →ₗ[ℂ] (WordSiteIdx (pieceSites V.spin V.parity) U → ℂ) :=
    { toFun := fun y z => y z ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Ω := (V.tvec U).comp Ωc
  have hΩ : Function.Injective Ω := by
    intro y y' h
    have := tvec_injective U h
    ext z u
    exact congrFun this z
  have h3 : f.ω ∈ Submodule.span ℂ (NMor.ω '' routedSetC gens U cls) := by
    have : stVec '' routedSetC gens U cls = Ω '' (NMor.ω '' routedSetC gens U cls) := by
      rw [Set.image_image]
      rfl
    rw [this, ← Submodule.map_span] at h2'
    obtain ⟨y, hy, hyf⟩ := h2'
    have hyf' : f.ω = y := (hΩ hyf).symm
    rw [hyf']
    exact hy
  -- cut by D
  have h4 : f.ω ∈ Submodule.span ℂ ((fun ψ : V.NMor [] U => (V.cornerCut D ψ).ω) '' routedSetC gens U cls) := by
    have hcut : f.ω = cutLin U P f.ω := by
      rw [cutLin_ω D f hD, hf]
    rw [hcut]
    have := Submodule.mem_map_of_mem (f := cutLin U P) h3
    rw [Submodule.map_span, Set.image_image] at this
    refine (Submodule.span_mono ?_) this
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨ψ, hψ, (cutLin_ω D ψ hD).symm⟩
  -- canonical placements
  have h5 : f.ω ∈ Submodule.span ℂ (NMor.ω '' ((fun m : V.NMor [] U => V.cornerCut D m) ''
      {m | ∃ n b, (∀ j, n j ≤ U.length) ∧ canonicalPlacement V U cls gens (n, b) = some m})) := by
    refine Submodule.span_mono ?_ h4
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨m, hm, hcut⟩ := cut_routedC cls hcls gens D hD hψ
    exact ⟨V.cornerCut D m, ⟨m, hm, rfl⟩, hcut.symm⟩
  have h6 := mem_span_of_ω_mem_span f _ h5
  rwa [Set.image_image] at h6

end Colours

/-- **The spanning list of a closed family at a class alphabet** (Section 15):
for every finite class alphabet over the pieces and every closed family of states, a list of coloured
generators whose states lie in the family, spanning the corner states of the family at every class map
over the letters. -/
theorem exists_spanningForIn {C : Type} [Fintype C] [DecidableEq C] (letterOf : C → Fin V.pieces)
    {Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U))}
    (hF : V.ClosedStates Fam) : ∃ gens : List (V.ColouredGen C letterOf), V.SpanningForIn Fam gens := by
  let _ : LinearOrder C := LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  obtain rfl : ‹DecidableEq C› = @LinearOrder.toDecidableEq C _ := Subsingleton.elim _ _
  obtain ⟨gens, h1, h2⟩ := exists_spanningForIn_ord letterOf hF
  refine ⟨gens, h1, ?_⟩
  convert h2

/-- Structural maps lie in the realized subcategory of an algebraic realization. -/
theorem structural_mem_dom {P : PhaseRecipe R laws} (Rz : PhaseRealization V P) {U W : List (Fin V.pieces)}
    {φ : V.NMor U W} (hφ : V.IsStructural φ) : φ.1 ∈ Rz.dom U W := by
  induction hφ with
  | id U => exact Rz.id_mem U
  | symm a c => exact Rz.symm_mem a c
  | unit a => exact Rz.unit_mem a
  | mul a => exact Rz.mul_mem a
  | comp _ _ hg hf => exact Rz.comp_mem _ _ hf hg
  | tensor _ _ hf hg => exact Rz.tensor_mem _ _ hf hg
  | adj _ hf => exact Rz.adj_mem _ hf

/-- **The states of the realized domain form a closed family.** -/
theorem closedStates_dom {P : PhaseRecipe R laws} (Rz : PhaseRealization V P) :
    V.ClosedStates fun U => (Rz.dom [] U : Set (R.OMap (R.jflat V.base []) (R.jflat V.base U))) where
  zero_mem U := (Rz.dom [] U).zero_mem
  unit_mem := Rz.id_mem []
  comp_mem hφ hf := Rz.comp_mem _ _ hf (structural_mem_dom Rz hφ)
  tensor_mem hf hg := Rz.tensor_mem _ _ hf hg
  contract_mem {A _ _ _} hf hg :=
    Rz.comp_mem _ _ hf (Rz.tensor_mem _ _ (Rz.id_mem A) (Rz.adj_mem _ hg))

/-- **The spanning family at the colour alphabet inside the realized domain** (Section 15). -/
theorem colourSpanningIn {P : PhaseRecipe R laws} (Rz : PhaseRealization V P) : V.ColourSpanningIn Rz :=
  exists_spanningForIn V.colourLetter (closedStates_dom Rz)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
