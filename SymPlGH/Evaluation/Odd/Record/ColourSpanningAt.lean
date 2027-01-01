module

public import SymPlGH.Evaluation.Odd.Record.ClosedStatesAt
public import SymPlGH.Evaluation.Odd.Record.ColourSpanningProof

@[expose] public section

attribute [local simp] Function.swap

/-!
# The spanning family at a member of the phase calculation

See Section 15.

At a member `C` of the phase calculation over an abstract action:

* the complex relation descends to the record field (`mem_span_of_ω_mem_span`, through `omega_faithful_span` and
  `mem_span_of_map_eq_sum`), and on a word of read pieces the cut `D ψ D` by a corner state reads as the cut of the
  operator coordinates by the operator of `D` (`cutLin_ω`);
* a state `f` of a word `W` with a colouring `c` of its positions over its letters is the coloured factor `cF c f`,
  the lift of its tensor along the colours; tensor products of coloured states are coloured states of the
  concatenation (`cF_tensor`), the exponent product of the coloured factors of a list of coloured generators is the
  coloured factor of the exponent product of the states (`expF_reidxC`), and on a word of read pieces a placed
  exponent product on a colour sequence is the lift of the tensor of a routing of the exponent product along a
  colour-preserving bijection (`placedSet_subsetC`);
* `SpanningForIn`, `ColourSpanningIn`: the spanning property inside a family of states, on words of read pieces, and
  at the colour alphabet inside the domain of a realization.

For a finite class alphabet `Cl` over the pieces and a closed family of states `Fam` (`ClosedStates`), the states of
`Fam` as neutral tensors (`neutralDataIn`) pulled back to the colours (`NeutralData.pullback`, each class with its
own copy of its letter algebra) have a finite spanning list (`exists_spanning_generators`), whose members are coloured
states of `Fam` (`exists_cgen`). For a corner state `f = D f D` of `Fam` on a word of read pieces at a class map `cls`
over the letters, the lift of the tensor of `f` along `cls` is invariant under the class-even permutations, hence a
combination of placed exponent products (`mem_span_placedSet`), i.e. of the lifts of the routings of exponent products
along colour-preserving bijections; reading at the tags of `cls`, the tensor of `f` is a combination of the tensors of
these routings. Cut by `D`, a routing is the cut of the canonical placement of its coset (`cut_routedC`), and the
relation descends to the record field. This is `exists_spanningForIn`; at the domain of a realization it is
`colourSpanningIn`, and over all actual states it is the spanning family of Lemma 15.24 (`spanningFacts`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (iteTrue cgetL length_repColours ClassEven classEven_inv classCount_eq_card classEven_cosetF
  placeEquivF get_placeEquivF nthIndexOf swappedRank classCount cgetL_ofFn count_eq_card)
open VerShared (SiteVar sitePar opMat opCoords opCoords_opMat cutLin reidx_lift cgetL_append length_repWord eFun
  classAverageOp classPerms mem_classPerms permOp permOp_conjTranspose permOp_eq_gradedRoute classAverageOp_mul_permOp
  permOp_mul_classAverageOp letters_of_classEven ordOf exists_opCoords opCoords_injective RouteValid routeValid_eFun
  eFun_val gradedRoute gradedRoute_congr gradedRoute_mul tvec tvec_injective tvec_conj conj_cornerC)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## Descent to the record field and the cut by a corner state -/

/-- **Descent** at the member: a map whose reading is a complex combination of the readings of actual maps is a
combination of them over the record field. -/
theorem mem_span_of_ω_mem_span {U W : List (Fin V.pieces)} (f : C.NMor U W) (T : Set (C.NMor U W))
    (h : f.ω ∈ Submodule.span ℂ (NMor.ω '' T)) :
    f.1 ∈ Submodule.span L.K ((fun m : C.NMor U W => m.1) '' T) := by
  classical
  obtain ⟨k, c, g, hg⟩ := Submodule.mem_span_set'.mp h
  choose m hmT hm using fun i => (g i).2
  set s : Finset (R.OMap (A.nw U) (A.nw W)) := insert f.1 (Finset.univ.image fun i => (m i).1)
  set z : R.OMap (A.nw U) (A.nw W) → ℂ := fun x =>
    (∑ i ∈ Finset.univ.filter (fun i => (m i).1 = x), c i) - if x = f.1 then 1 else 0
  have hs : ∀ x ∈ s, x ∈ C.actual U W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact f.2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (m i).2
  have hexpand : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (Φ : R.OMap (A.nw U) (A.nw W) → M),
      ∑ x ∈ s, z x • Φ x = ∑ i, c i • Φ (m i).1 - Φ f.1 := by
    intro M _ _ Φ
    simp only [z, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
    first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => (m i).1) (t := s)
        (fun i _ => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    · simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq' s f.1 Φ, iteTrue _ _ (Finset.mem_insert_self _ _)]
  have hzero : ∑ x ∈ s, z x • C.omega U W (cplx x) = 0 := by
    rw [hexpand (fun x => C.omega U W (cplx x)), sub_eq_zero]
    refine Eq.trans ?_ hg
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hm i]
    rfl
  have h2 := C.omega_faithful_span s z hs hzero
  rw [hexpand cplx, sub_eq_zero] at h2
  have hmap : f.1.map L.complexEmbedding = ∑ i, c i • ((m i).1).map L.complexEmbedding := h2.symm
  have hmem := SymPlGH.Algebra.mem_span_of_map_eq_sum L.complexEmbedding f.1 (fun i => (m i).1) c hmap
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨i, rfl⟩
  exact ⟨m i, hmT i, rfl⟩

/-- The coordinates of a state are the operator coordinates of its matrix. -/
theorem ω_eq_opCoords {U : List (Fin V.pieces)} (ψ : C.NMor [] U) :
    ψ.ω = opCoords U (opMat U fun z => ψ.ω z ()) := by
  ext z u
  rw [opCoords_opMat]

/-- **The cut by a corner state reads as the cut of the operator coordinates**, on a word of read pieces. -/
theorem cutLin_ω {U : List (Fin V.pieces)} (hU : C.LiveWord U) (D ψ : C.NMor [] U)
    {P : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hD : D.ω = opCoords U P) :
    cutLin U P ψ.ω = (cornerCut D ψ).ω := by
  change opCoords U (P * opMat U (fun z => ψ.ω z ()) * P) = _
  rw [cornerCut, ω_wordProd hU (ω_wordProd hU hD (ω_eq_opCoords ψ)) hD]

/-! ## Coloured states -/

section ColouredStates

variable {Cl : Type} [Fintype Cl] [LinearOrder Cl]

/-- **The coloured factor of a state** with a colouring of its positions, at the member. -/
def cF {W : List (Fin V.pieces)} (c : Fin W.length → Cl) (f : C.NMor [] W) : Factor Cl (Cl × V.SiteVar) :=
  ⟨W.length, c, liftVec c (stVec f)⟩

/-- **The tensor product of coloured states** is the coloured state of the concatenation. -/
theorem cF_tensor {W W' : List (Fin V.pieces)} (cl cl' : List Cl) (h : cl.length = W.length)
    (h' : cl'.length = W'.length) (h'' : (cl ++ cl').length = (W ++ W').length)
    (f : C.NMor [] W) (g : C.NMor [] W') :
    ((cF (cgetL cl h) f).tensor (cF (cgetL cl' h') g)).Reidx (tagPar sitePar)
      (cF (W := W ++ W') (cgetL (cl ++ cl') h'') (f.tensor g)) := by
  have hv : ((stFactor f).tensor (stFactor g)).vec =
      permVecE sitePar (finCongr List.length_append) (stVec (C := C) (U := W ++ W') (f.tensor g)) := by
    show tensorVec (stVec f) (stVec g) = _
    funext u
    rw [permVecE_apply_of_strictMono (strictMono_finCongr _), stVec_tensor]
    simp only [Equiv.apply_symm_apply]
  have h1 := reidx_lift (F := (stFactor f).tensor (stFactor g)) (G := stFactor (C := C) (U := W ++ W')
    (f.tensor g)) (finCongr List.length_append) hv (Fin.append (cgetL cl h) (cgetL cl' h')) (cgetL (cl ++ cl') h'')
    (fun a => cgetL_append cl cl' h h' h'' a)
  have h2 : (cF (cgetL cl h) f).tensor (cF (cgetL cl' h') g) =
      (⟨((stFactor f).tensor (stFactor g)).len, Fin.append (cgetL cl h) (cgetL cl' h'),
        liftVec (Fin.append (cgetL cl h) (cgetL cl' h')) ((stFactor f).tensor (stFactor g)).vec⟩ :
          Factor Cl (Cl × V.SiteVar)) := by
    simp only [cF, Factor.tensor, liftVec_tensor]
  rw [h2]
  exact h1

/-- The coloured factor of the unit. -/
theorem cF_unit_reidx :
    (Factor.unit Cl (Cl × V.SiteVar)).Reidx (tagPar sitePar) (cF (W := []) Fin.elim0 (NMor.id C [])) := by
  obtain ⟨e, -, hv⟩ := unit_reidx (C := C)
  have h1 := reidx_lift (C := Cl) (F := Factor.unit (Fin V.pieces) V.SiteVar) (G := stFactor (NMor.id C [])) e hv
    Fin.elim0 Fin.elim0 (fun a => a.elim0)
  have h2 : Factor.unit Cl (Cl × V.SiteVar) = ⟨0, Fin.elim0, liftVec Fin.elim0 (fun _ => (1 : ℂ))⟩ := by
    simp only [Factor.unit]
    congr 1
  rw [h2]
  exact h1

/-! ## Exponent products of coloured generators -/

variable {letterOf : Cl → Fin V.pieces}

/-- The letters of the expanded colours are the expanded word. -/
theorem map_expColours : ∀ (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ),
    (expColours gs ks).map letterOf = expWord gs ks
  | [], _ => by simp [expColours, expWord]
  | _ :: _, [] => by simp [expColours, expWord]
  | g :: gs, k :: ks => by
    simp only [expColours, expWord, List.map_append, map_expColours gs ks]
    congr 1
    have hg : (List.ofFn g.colour).map letterOf = g.word := by
      rw [List.map_ofFn]
      conv_rhs => rw [← List.ofFn_get g.word]
      exact congrArg List.ofFn (funext g.colour_letter)
    induction k with
    | zero => rfl
    | succ k ih => simp only [VerificationData.repColours, VerShared.repWord, List.map_append, hg, ih]

/-- The colour list of a generator has the length of its word. -/
theorem length_ofFn_colour (g : C.ColouredGen Cl letterOf) : (List.ofFn g.colour).length = g.word.length :=
  List.length_ofFn

/-- The repeated colours of a generator have the length of its repeated word. -/
theorem length_repColours_gen (g : C.ColouredGen Cl letterOf) (k : ℕ) :
    (VerificationData.repColours (List.ofFn g.colour) k).length = (VerShared.repWord g.word k).length := by
  rw [length_repColours, length_repWord, length_ofFn_colour]

/-- The expanded colours have the length of the expanded word. -/
theorem length_expColours : ∀ (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ),
    (expColours gs ks).length = (expWord gs ks).length
  | g :: gs, k :: ks => by
    rw [expColours, expWord, List.length_append, List.length_append, length_repColours_gen,
      length_expColours gs ks]
  | [], _ => rfl
  | _ :: _, [] => rfl

/-- The coloured factor of a coloured generator. -/
def genFactor (g : C.ColouredGen Cl letterOf) : Factor Cl (Cl × V.SiteVar) :=
  cF (cgetL (List.ofFn g.colour) (length_ofFn_colour g)) g.state

/-- The repeated factor of a generator, reindexed. -/
theorem repF_reidxC (g : C.ColouredGen Cl letterOf) : ∀ k,
    (repF _ _ (genFactor g) k).Reidx (tagPar sitePar)
      (cF (cgetL (VerificationData.repColours (List.ofFn g.colour) k) (length_repColours_gen g k))
        (repState C g.state k))
  | 0 => cF_unit_reidx.trans (by
      have : (cgetL (VerificationData.repColours (List.ofFn g.colour) 0) (length_repColours_gen g 0) :
          Fin (VerShared.repWord g.word 0).length → Cl) = Fin.elim0 := funext fun i => i.elim0
      rw [this]
      exact Factor.Reidx.refl _)
  | k + 1 => ((Factor.Reidx.refl _).tensor (repF_reidxC g k)).trans (cF_tensor _ _ _ _ _ _ _)

/-- The expanded factor of generators, reindexed. -/
theorem expF_reidxC : ∀ (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ),
    (expF _ _ (gs.map genFactor) ks).Reidx (tagPar sitePar)
      (cF (cgetL (expColours gs ks) (length_expColours gs ks)) (expState C gs ks))
  | g :: gs, k :: ks => ((repF_reidxC g k).tensor (expF_reidxC gs ks)).trans (cF_tensor _ _ _ _ _ _ _)
  | [], ks => by
    have : (cgetL (expColours ([] : List (C.ColouredGen Cl letterOf)) ks) (length_expColours [] ks) :
        Fin (expWord ([] : List (C.ColouredGen Cl letterOf)) ks).length → Cl) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [List.map_nil, expF, expState]
    rw [this]
    exact cF_unit_reidx
  | g :: gs, [] => by
    have : (cgetL (expColours (g :: gs) []) (length_expColours (g :: gs) []) :
        Fin (expWord (g :: gs) []).length → Cl) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [List.map_cons, expF, expState]
    rw [this]
    exact cF_unit_reidx

/-- The letter of each expanded colour is the letter of the expanded word at that position. -/
theorem letterOf_expColours (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ)
    (a : Fin (expWord gs ks).length) :
    letterOf (cgetL (expColours gs ks) (length_expColours gs ks) a) = (expWord gs ks).get a := by
  have h := map_expColours gs ks
  simp only [cgetL, List.get_eq_getElem, Fin.val_cast]
  rw [← List.getElem_map letterOf]
  · exact List.getElem_of_eq h _
  · simp [length_expColours]

/-! ## Colour-preserving routings -/

/-- The exponent products routed to a word along colour-preserving bijections of positions, at the member. -/
def routedSetC (gs : List (C.ColouredGen Cl letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → Cl) :
    Set (C.NMor [] U) :=
  {ψ | ∃ ks : List ℕ, ks.length = gs.length ∧ (∀ k ∈ ks, k ≤ U.length) ∧
    ∃ (e : Fin (expWord gs ks).length ≃ Fin U.length) (φ : C.NMor (expWord gs ks) U),
      (∀ a, cgetL (expColours gs ks) (length_expColours gs ks) a = cls (e a)) ∧ ConjBy φ (eFun e) ∧
        ψ = φ.comp (expState C gs ks)}

/-- **The placed exponent products are lifts of the tensors of routed exponent products**, on a word of read
pieces. -/
theorem placedSet_subsetC (gs : List (C.ColouredGen Cl letterOf)) (U : List (Fin V.pieces)) (hU : C.LiveWord U)
    (cls : Fin U.length → Cl) (hcls : ∀ i, letterOf (cls i) = U.get i) :
    placedSet (tagPar sitePar) (gs.map genFactor) U.length cls ⊆
      (fun ψ : C.NMor [] U => liftVec cls (stVec ψ)) '' routedSetC gs U cls := by
  rintro _ ⟨ks, hlen, hks, e₀, hc₀, rfl⟩
  obtain ⟨e₁, hc₁, hv₁⟩ := expF_reidxC gs ks
  let e : Fin (expWord gs ks).length ≃ Fin U.length := e₁.trans e₀
  have hcol : ∀ a, cgetL (expColours gs ks) (length_expColours gs ks) a = cls (e a) :=
    fun a => (hc₁ a).trans (hc₀ _)
  have hlet : ∀ a, (expWord gs ks).get a = U.get (e a) := fun a => by
    rw [← letterOf_expColours, hcol, hcls]
  have hE : C.LiveWord (expWord gs ks) := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have h1 := hlet ⟨i, hi⟩
    rw [List.get_eq_getElem] at h1
    rw [h1]
    exact hU _ (by simp)
  obtain ⟨φ, -, hφ⟩ := exists_routeMor (C := C) e hlet
  refine ⟨φ.comp (expState C gs ks), ⟨ks, by simpa using hlen, hks, e, φ, hcol, hφ, rfl⟩, ?_⟩
  show liftVec cls (stVec (φ.comp (expState C gs ks))) = permVecE (tagPar sitePar) e₀ (expF _ _ _ ks).vec
  rw [hv₁, permVecE_trans]
  show liftVec cls _ = permVecE (tagPar sitePar) e (liftVec _ (stVec (expState C gs ks)))
  rw [liftVec_permVecE, stVec_comp_of_conjBy hE e hlet hφ]
  congr 1
  funext i
  rw [hcol, Equiv.apply_symm_apply]

end ColouredStates

/-! ## The spanning property at the member -/

variable (C) in
/-- **The spanning property inside a family of states** at the member (Lemma 15.24 and Theorem 15.20): the generator
states lie in the family `Sf`, and every corner state of the family on a word of read pieces at a class map over the
letters is spanned by the cuts of the canonical placements. -/
def SpanningForIn {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (Sf : ∀ U : List (Fin V.pieces), Set (R.OMap (A.nw []) (A.nw U))) (gens : List (C.ColouredGen Cl letterOf)) :
    Prop :=
  (∀ g ∈ gens, g.state.1 ∈ Sf g.word) ∧
  ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → Cl), (∀ i, letterOf (cls i) = U.get i) → C.LiveWord U →
    ∀ D f : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls) → cornerCut D f = f → f.1 ∈ Sf U →
      f.1 ∈ Submodule.span L.K
        ((fun m : C.NMor [] U => (cornerCut D m).1) ''
          {m | ∃ n b, (∀ j, n j ≤ U.length) ∧ canonicalPlacement C U cls gens (n, b) = some m})

variable (C) in
/-- **The spanning family at the colour alphabet inside a realized domain** at the member
(Lemma 15.24 and Theorem 15.20). -/
def ColourSpanningIn {P : PhaseRecipe R laws} (Rz : C.Realization P) : Prop :=
  ∃ gens : List (C.ColouredGen V.Colour V.colourLetter),
    C.SpanningForIn (fun U => (Rz.dom [] U : Set (R.OMap (A.nw []) (A.nw U)))) gens

section Colours

variable {Cl : Type} [Fintype Cl] [LinearOrder Cl] {letterOf : Cl → Fin V.pieces}

/-- **The cut of a colour-preserving routing is the cut of the canonical placement of its coset**, on a word of read
pieces. -/
theorem cut_routedC {U : List (Fin V.pieces)} (hU : C.LiveWord U) (cls : Fin U.length → Cl)
    (hcls : ∀ i, letterOf (cls i) = U.get i) (gs : List (C.ColouredGen Cl letterOf))
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {ψ : C.NMor [] U}
    (hψ : ψ ∈ routedSetC gs U cls) :
    ∃ m, (∃ n b, (∀ j, n j ≤ U.length) ∧ canonicalPlacement C U cls gs (n, b) = some m) ∧
      (cornerCut D ψ).ω = (cornerCut D m).ω := by
  classical
  have hcls' : ∀ i j, cls i = cls j → U.get i = U.get j := fun i j h => by rw [← hcls, h, hcls]
  obtain ⟨ks, hlen, hks, e, φ, hcol, hφ, rfl⟩ := hψ
  obtain ⟨n, rfl⟩ : ∃ n : Fin gs.length → ℕ, List.ofFn n = ks :=
    ⟨fun j => ks.get (Fin.cast hlen.symm j), by
      conv_rhs => rw [← List.ofFn_get ks]
      exact (List.ofFn_congr hlen ks.get).symm⟩
  have hEW : (expColours gs (List.ofFn n)).length = (expWord gs (List.ofFn n)).length :=
    length_expColours gs (List.ofFn n)
  have hgetE : ∀ a : Fin (expWord gs (List.ofFn n)).length,
      (expColours gs (List.ofFn n)).get (Fin.cast hEW.symm a) = cls (e a) := hcol
  have hcount : ∀ c, (expColours gs (List.ofFn n)).count c = classCount cls c := by
    intro c
    rw [count_eq_card, classCount_eq_card, ← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr (((finCongr hEW).trans e).subtypeEquiv fun a => ?_)
    have := hgetE (finCongr hEW a)
    simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] at this
    simp only [Equiv.trans_apply, finCongr_apply]
    rw [this]
  have hUE : U.length = (expColours gs (List.ofFn n)).length := by
    rw [hEW]; exact (eq_of_finEquiv e).symm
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
  obtain ⟨φb, hφb, hcb⟩ := exists_routeMor (C := C) sb.symm hletb
  set κ : Perm (Fin U.length) := e.symm.trans sb.symm
  have hκ : ClassEven cls κ := by
    have hk : κ = π'.trans sbE.symm := by
      ext i
      simp [κ, π', sb]
    rw [hk]
    exact hκ'
  refine ⟨φb.comp (expState C gs (List.ofFn n)), ⟨n, b, fun j => hks _ (List.mem_ofFn.mpr ⟨j, rfl⟩), ?_⟩, ?_⟩
  · simp only [canonicalPlacement]
    rw [iteTrue _ _ hcount]
    have hord : (List.ofFn fun i => nthIndexOf (expColours gs (List.ofFn n)) (cls i) (swappedRank cls b i)) =
        ordOf sb.symm := by
      simp only [ordOf, Equiv.symm_symm]
      rfl
    rw [hord, hφb]
    rfl
  · obtain ⟨X₀, hX₀⟩ := exists_opCoords (expState C gs (List.ofFn n)).ω
    have hσ : ClassEven cls κ⁻¹ := classEven_inv cls hκ
    have hlσ := letters_of_classEven U cls hcls' hσ
    have hvσ : RouteValid U U (eFun (κ⁻¹ : Perm (Fin U.length))) :=
      routeValid_eFun (κ⁻¹ : Perm (Fin U.length)) fun a => by
        have := hlσ (κ⁻¹ a)
        rw [show κ⁻¹⁻¹ (κ⁻¹ a) = a by simp] at this
        exact this
    have hvb : RouteValid (expWord gs (List.ofFn n)) U (eFun sb.symm) := routeValid_eFun sb.symm hletb
    have hlE : C.LiveWord (expWord gs (List.ofFn n)) := routeValid_liveWord_src hvb hU
    have hG : gradedRoute (expWord gs (List.ofFn n)) U (eFun e) =
        V.permOp U κ⁻¹ * gradedRoute (expWord gs (List.ofFn n)) U (eFun sb.symm) := by
      rw [permOp_eq_gradedRoute U κ⁻¹ hlσ]
      rw [gradedRoute_congr U U (f' := eFun (κ⁻¹ : Perm (Fin U.length)))
        (fun p hp => by rw [eFun_val (κ⁻¹ : Perm (Fin U.length)) ⟨p, hp⟩]; simp only [hp, dite_true]; rfl)]
      rw [gradedRoute_mul hvb hvσ]
      refine gradedRoute_congr (expWord gs (List.ofFn n)) U fun p hp => ?_
      rw [eFun_val (κ⁻¹ : Perm (Fin U.length)) ⟨p, hp⟩, eFun_val e ⟨p, hp⟩]
      have : ((κ⁻¹ : Perm (Fin U.length)).symm ⟨p, hp⟩) = κ ⟨p, hp⟩ := rfl
      rw [this, eFun_val sb.symm (κ ⟨p, hp⟩)]
      simp [κ]
    have h1 : (φ.comp (expState C gs (List.ofFn n))).ω = opCoords U (gradedRoute (expWord gs (List.ofFn n)) U
        (eFun e) * X₀ * (gradedRoute (expWord gs (List.ofFn n)) U (eFun e))ᴴ) := by
      rw [NMor.ω_comp, hX₀, hφ hlE X₀]
    have h2 : (φb.comp (expState C gs (List.ofFn n))).ω = opCoords U (gradedRoute (expWord gs (List.ofFn n)) U
        (eFun sb.symm) * X₀ * (gradedRoute (expWord gs (List.ofFn n)) U (eFun sb.symm))ᴴ) := by
      rw [NMor.ω_comp, hX₀, hcb hlE X₀]
    rw [cornerCut, cornerCut, ω_wordProd hU (ω_wordProd hU hD h1) hD, ω_wordProd hU (ω_wordProd hU hD h2) hD]
    apply congrArg (opCoords U)
    have hmem : κ⁻¹ ∈ V.classPerms U cls := (mem_classPerms U cls κ⁻¹).mpr hσ
    have hmem' : κ⁻¹⁻¹ ∈ V.classPerms U cls := (mem_classPerms U cls κ⁻¹⁻¹).mpr (classEven_inv cls hσ)
    rw [hG, Matrix.conjTranspose_mul, permOp_conjTranspose U κ⁻¹ hlσ]
    simp only [← Matrix.mul_assoc]
    rw [classAverageOp_mul_permOp U cls hcls' hmem]
    simp only [Matrix.mul_assoc]
    rw [permOp_mul_classAverageOp U cls hcls' hmem']

/-! ## The spanning list of a closed family at a class alphabet -/

variable {Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (A.nw []) (A.nw U))}

/-- **A neutral tensor on colours of a closed family is a coloured state of the family.** -/
theorem exists_cgen (hF : C.ClosedStates Fam) {F : Factor Cl (Cl × V.SiteVar)}
    (hF' : F ∈ ((C.neutralDataIn hF).pullback letterOf zero_mem_stateSetIn
      (fun hx S => posSign_mem_stateSetIn hF hx S)).St) :
    ∃ g : C.ColouredGen Cl letterOf, g.state.1 ∈ Fam g.word ∧ F.Reidx (tagPar sitePar) (genFactor g) := by
  obtain ⟨n, col', x'⟩ := F
  obtain ⟨x, hx, rfl⟩ := hF'
  rcases mem_stateSetIn_iff.mp hx with rfl | ⟨U, f, -, hf, e, hc, hv⟩
  · refine ⟨⟨List.ofFn fun i => letterOf (col' i), fun a => col' (Fin.cast List.length_ofFn a),
      fun a => by simp; rfl, zeroState C _⟩, hF.zero_mem _, ?_⟩
    have h := reidx_lift (F := ⟨n, fun i => letterOf (col' i), 0⟩)
      (G := stFactor (zeroState C (List.ofFn fun i => letterOf (col' i)))) (finCongr List.length_ofFn)
      (by
        show 0 = permVecE sitePar _ (stVec (zeroState C _))
        rw [stVec_zeroState, map_zero])
      col' (fun a => col' (Fin.cast List.length_ofFn a)) (fun _ => rfl)
    unfold genFactor cF
    rw [cgetL_ofFn]
    exact h
  · refine ⟨⟨U, fun a => col' (e a), fun a => (hc a).symm, f⟩, hf, ?_⟩
    have h := reidx_lift (F := ⟨n, fun i => letterOf (col' i), x⟩) (G := stFactor f) e hv col'
      (fun a => col' (e a)) (fun _ => rfl)
    unfold genFactor cF
    rw [cgetL_ofFn]
    exact h

/-- A pointwise relation between factors and coloured generators. -/
theorem forall₂_cgen {P : Factor Cl (Cl × V.SiteVar) → Prop} (cg : ∀ F, P F → C.ColouredGen Cl letterOf)
    (hcg : ∀ F (h : P F), F.Reidx (tagPar sitePar) (genFactor (cg F h))) :
    ∀ (l : List (Factor Cl (Cl × V.SiteVar))) (h : ∀ F ∈ l, P F),
      List.Forall₂ (Factor.Reidx (tagPar sitePar)) l ((l.pmap cg h).map genFactor)
  | [], _ => List.Forall₂.nil
  | F :: l, _ => List.Forall₂.cons (hcg F _) (forall₂_cgen cg hcg l _)

/-- **The spanning list of a closed family at a class alphabet** (Section 15), for a
linear order on the classes. -/
theorem exists_spanningForIn_ord (letterOf : Cl → Fin V.pieces) (hF : C.ClosedStates Fam) :
    ∃ gens : List (C.ColouredGen Cl letterOf), (∀ g ∈ gens, g.state.1 ∈ Fam g.word) ∧
      ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → Cl), (∀ i, letterOf (cls i) = U.get i) → C.LiveWord U →
        ∀ D f : C.NMor [] U, D.ω = opCoords U (V.classAverageOp U cls) → cornerCut D f = f →
          f.1 ∈ Fam U →
            f.1 ∈ Submodule.span L.K ((fun m : C.NMor [] U => (cornerCut D m).1) ''
              {m | ∃ n b, (∀ j, n j ≤ U.length) ∧ canonicalPlacement C U cls gens (n, b) = some m}) := by
  classical
  set D₀ := C.neutralDataIn hF
  set D' := D₀.pullback letterOf zero_mem_stateSetIn (fun hx S => posSign_mem_stateSetIn hF hx S)
  obtain ⟨gensF, hgensF, hspan⟩ := D'.exists_spanning_generators
  have hcg : ∀ F, F ∈ D'.St → ∃ g : C.ColouredGen Cl letterOf, g.state.1 ∈ Fam g.word ∧
      F.Reidx (tagPar sitePar) (genFactor g) := fun F hF' => exists_cgen hF hF'
  choose cg hcgF hcgR using hcg
  have hmemSt : ∀ F ∈ gensF, F ∈ D'.St := fun F hF' => (hgensF F hF').1
  set gens := gensF.pmap cg hmemSt
  refine ⟨gens, fun g hg => ?_, ?_⟩
  · obtain ⟨F, hF', rfl⟩ := List.mem_pmap.mp hg
    exact hcgF F _
  intro U cls hcls hU D f hD hf hfF
  have hcls' : ∀ i j, cls i = cls j → U.get i = U.get j := fun i j h => by rw [← hcls, h, hcls]
  set P := V.classAverageOp U cls
  obtain ⟨X, hX⟩ := exists_opCoords f.ω
  have hXP : X = P * X * P := by
    apply opCoords_injective U
    rw [← hX]
    conv_lhs => rw [← hf]
    rw [cornerCut, ω_wordProd hU (ω_wordProd hU hD hX) hD]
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
    exact stFactor_mem_in Fam hU hfF
  have hN : liftVec cls (stVec f) ∈ D'.N cls := D'.mem_N_of_mem ⟨stVec f, hSt, rfl⟩
  have hinv : ∀ σ, ClassEvenG cls σ → permVec (tagPar sitePar) σ (liftVec cls (stVec f)) =
      liftVec cls (stVec f) := by
    intro σ hσ
    rw [liftVec_permVec]
    have hc : (fun i => cls (σ⁻¹ i)) = cls := funext fun i => by
      have := hσ.1 (σ⁻¹ i)
      simpa using this.symm
    rw [hc, hinv0 σ hσ]
  have hs : ∀ g ∈ gensF, g.Supp (Prod.fst : Cl × V.SiteVar → Cl) := fun g hg => D'.supp g (hmemSt g hg)
  have h1 := mem_span_placedSet D' gensF hs hspan hN hinv
  have h2 : liftVec cls (stVec f) ∈ Submodule.span ℂ
      ((fun ψ : C.NMor [] U => liftVec cls (stVec ψ)) '' routedSetC gens U cls) :=
    Submodule.span_mono ((placedSet_mono (forall₂_cgen cg hcgR gensF hmemSt) _ _).trans
      (placedSet_subsetC gens U hU cls hcls)) h1
  -- reading at the tags of the classes
  have h2' : stVec f ∈ Submodule.span ℂ (stVec '' routedSetC gens U cls) := by
    have := Submodule.mem_map_of_mem (f := unliftVec cls) h2
    rw [Submodule.map_span, Set.image_image, unliftVec_liftVec] at this
    simpa only [unliftVec_liftVec] using this
  -- from tensors to readings
  let Ωc : SiteMatrix ℂ (pieceSites V.spin V.parity) [] U →ₗ[ℂ]
      (WordSiteIdx (pieceSites V.spin V.parity) U → ℂ) :=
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
  have h4 : f.ω ∈ Submodule.span ℂ ((fun ψ : C.NMor [] U => (cornerCut D ψ).ω) '' routedSetC gens U cls) := by
    have hcut : f.ω = cutLin U P f.ω := by
      rw [cutLin_ω hU D f hD, hf]
    rw [hcut]
    have := Submodule.mem_map_of_mem (f := cutLin U P) h3
    rw [Submodule.map_span, Set.image_image] at this
    refine (Submodule.span_mono ?_) this
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨ψ, hψ, (cutLin_ω hU D ψ hD).symm⟩
  -- canonical placements
  have h5 : f.ω ∈ Submodule.span ℂ (NMor.ω '' ((fun m : C.NMor [] U => cornerCut D m) ''
      {m | ∃ n b, (∀ j, n j ≤ U.length) ∧ canonicalPlacement C U cls gens (n, b) = some m})) := by
    refine Submodule.span_mono ?_ h4
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨m, hm, hcut⟩ := cut_routedC hU cls hcls gens D hD hψ
    exact ⟨cornerCut D m, ⟨m, hm, rfl⟩, hcut.symm⟩
  have h6 := mem_span_of_ω_mem_span f _ h5
  rwa [Set.image_image] at h6

end Colours

/-- **The spanning list of a closed family at a class alphabet** (Section 15) at the
member: for every finite class alphabet over the pieces and every closed family of states, a list of coloured
generators whose states lie in the family, spanning the corner states of the family on words of read pieces at every
class map over the letters. -/
theorem exists_spanningForIn {Cl : Type} [Fintype Cl] [DecidableEq Cl] (letterOf : Cl → Fin V.pieces)
    {Fam : ∀ U : List (Fin V.pieces), Set (R.OMap (A.nw []) (A.nw U))}
    (hF : C.ClosedStates Fam) : ∃ gens : List (C.ColouredGen Cl letterOf), C.SpanningForIn Fam gens := by
  let _ : LinearOrder Cl := LinearOrder.lift' (Fintype.equivFin Cl) (Fintype.equivFin Cl).injective
  obtain rfl : ‹DecidableEq Cl› = @LinearOrder.toDecidableEq Cl _ := Subsingleton.elim _ _
  obtain ⟨gens, h1, h2⟩ := exists_spanningForIn_ord letterOf hF
  refine ⟨gens, h1, ?_⟩
  convert h2

/-- Structural maps lie in the realized subcategory of a realization at the member. -/
theorem structural_mem_dom {P : PhaseRecipe R laws} (Rz : C.Realization P) {U W : List (Fin V.pieces)}
    {φ : C.NMor U W} (hφ : C.IsStructural φ) : φ.1 ∈ Rz.dom U W := by
  induction hφ with
  | id U => exact Rz.id_mem U
  | symm a c => exact Rz.symm_mem a c
  | unit a => exact Rz.unit_mem a
  | mul a => exact Rz.mul_mem a
  | comp _ _ hg hf => exact Rz.comp_mem _ _ hf hg
  | tensor _ _ hf hg => exact Rz.tensor_mem _ _ hf hg
  | adj _ hf => exact Rz.adj_mem _ hf

/-- **The states of the realized domain form a closed family.** -/
theorem closedStates_dom {P : PhaseRecipe R laws} (Rz : C.Realization P) :
    C.ClosedStates fun U => (Rz.dom [] U : Set (R.OMap (A.nw []) (A.nw U))) where
  zero_mem U := (Rz.dom [] U).zero_mem
  unit_mem := Rz.id_mem []
  comp_mem hφ hf := Rz.comp_mem _ _ hf (structural_mem_dom Rz hφ)
  tensor_mem hf hg := Rz.tensor_mem _ _ hf hg
  contract_mem {A₁ _ _ _} hf hg :=
    Rz.comp_mem _ _ hf (Rz.tensor_mem _ _ (Rz.id_mem A₁) (Rz.adj_mem _ hg))

variable (C) in
/-- **The spanning family at the colour alphabet inside the realized domain** at the member
(Lemma 15.24 and Theorem 15.20). -/
theorem colourSpanningIn {P : PhaseRecipe R laws} (Rz : C.Realization P) : C.ColourSpanningIn Rz :=
  exists_spanningForIn V.colourLetter (closedStates_dom Rz)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
