module

public import SymPlGH.Paper.WireSystemRealisableBoxes
public import SymPlGH.Paper.WireSystemRouteRealisableForm

/-!
# The laws (B3) to (B5) for the realisable boxes, and Lemma 14.20

At the wire system that finite type provides at the matrix of the datum, the boxes are the realisable vectors and the
maps of the system the realisable maps commuting with the passages of both colours (`IsRealisableBox`,
`IsSystemMap`). A *base-vector form* is now a vector `J(β_{N'} ⊗ β_N)` with `J` a map of the system
(`IsSystemForm`). This file proves:

* the realisable maps compose in series and in parallel, and bend (`IsRealisableMap.series`,
  `IsRealisableMap.parallel`, `IsRealisableMap.bendInput`);
* (B3) every base vector is a box (`isRealisable_baseVector`);
* Lemma 14.20(a): every realisable vector on a string is a nonzero multiple of one base-vector form, with both base
  vectors present (`realisable_baseVectorForm`), and so (B4) every box is a finite sum of base-vector forms, one
  term sufficing (`IsRealisableBox.exists_forms`);
* Lemma 14.20(b): every linear combination of realisable vectors on a string is a sum of at most `dim Y`
  base-vector forms (`exists_systemForms_of_combination`);
* (B5) the two emitted vectors of every base-vector form are boxes, the bent leg after the string
  (`isRealisable_emitted`, `isRealisable_emittedRight`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

variable (X) in
/-- **A base-vector form with a map of the system** on the string `Y`: a vector `J(β_{N'} ⊗ β_N)`, for the base
vectors of at most one displacement wire of the right side and of at most one of the left side, in this order, and
a map `J` of the system from their string into `Y`. -/
def IsSystemForm (Y : Word) (ψ : List ℕ → (routeLetters X).K.K) : Prop :=
  ∃ (oR oL : Option ℕ) (J : List ℕ → List ℕ → (routeLetters X).K.K),
    (∀ ω ∈ oR, ω ∈ (𝕋).vacua true) ∧ (∀ ω ∈ oL, ω ∈ (𝕋).vacua false) ∧
    IsSystemMap X (baseWord X (oR.toList ++ oL.toList)) Y J ∧
    ∀ y, Valid (𝕋).old.dim Y y →
      ψ y = sumOver (𝕋).old.dim (baseWord X (oR.toList ++ oL.toList))
        (fun b => J y b * baseState X (oR.toList ++ oL.toList) b)

/-! ## Series, parallel and bending -/

/-- **Realisable maps compose in series.** -/
theorem IsRealisableMap.series {U V W : Word} (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters)
    {M N : List ℕ → List ℕ → (routeLetters X).K.K} (hM : IsRealisableMap X U V M) (hN : IsRealisableMap X V W N) :
    IsRealisableMap X U W fun o i => sumOver (𝕋).alphabet.dim V fun m => N o m * M m i := by
  rcases hM with m | zm
  · rcases hN with n | zn
    · exact Or.inl (RangeMap.series (routeRailCoords X).iso (mem_railLetters hV) m n)
    · refine Or.inr fun o i vo vi => ?_
      show sumOver _ V _ = 0
      rw [sumOver_congr _ V fun m vm => by rw [show N o m = 0 from zn o m vo vm, zero_mul]]
      exact sumOver_zeros _ V
  · refine Or.inr fun o i vo vi => ?_
    show sumOver _ V _ = 0
    rw [sumOver_congr _ V fun m vm => by rw [show M m i = 0 from zm m i vm vi, mul_zero]]
    exact sumOver_zeros _ V

/-- **Realisable maps compose in parallel.** -/
theorem IsRealisableMap.parallel {U V U' V' : Word} (hU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters)
    (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters) (hU' : ∀ a ∈ U', a.1 ∈ (𝕋).oldLetters)
    (hV' : ∀ a ∈ V', a.1 ∈ (𝕋).oldLetters) {M M' : List ℕ → List ℕ → (routeLetters X).K.K}
    (hM : IsRealisableMap X U V M) (hM' : IsRealisableMap X U' V' M') :
    IsRealisableMap X (U ++ U') (V ++ V')
      fun o i => M (o.take V.length) (i.take U.length) * M' (o.drop V.length) (i.drop U.length) := by
  rcases hM with m | zm
  · rcases hM' with m' | zm'
    · exact Or.inl (RangeMap.parallel (routeRailCoords X).currentLength (mem_railLetters hU) (mem_railLetters hV)
        (mem_railLetters hU') (mem_railLetters hV') m m')
    · exact Or.inr fun o i vo vi => by
        show M _ _ * M' _ _ = 0
        rw [zm' _ _ vo.drop_append vi.drop_append, mul_zero]
  · exact Or.inr fun o i vo vi => by
      show M _ _ * M' _ _ = 0
      rw [zm _ _ vo.take_append vi.take_append, zero_mul]

/-- **The input of a realisable map bends to the end of its output**: for a realisable map `M : U → V`, the vector on
`V U^∨` reading `M(v; u)` at `v u^r` is realisable. -/
theorem IsRealisableMap.bendInput {U V : Word} (hU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters)
    (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters) {M : List ℕ → List ℕ → (routeLetters X).K.K}
    (h : IsRealisableMap X U V M) :
    IsRealisable X (V ++ WordNode.dualWord U) fun o => M (o.take V.length) ((o.drop V.length).reverse) := by
  rcases h with m | zm
  · exact Or.inl (RangeMap.bendInput (routeRailCoords X).currentLength (mem_railLetters hU) (mem_railLetters hV) m)
  · refine Or.inr fun o i vo _ => zm _ _ vo.take_append ?_
    have v := valid_dualWord_reverse (vo.drop_append (u := V) (v := WordNode.dualWord U))
    rwa [dualWord_dualWord] at v

/-! ## The base vectors -/

/-- **Every base vector is a box** (law (B3) of Lemma 14.13): the vacuum of a current of the bank of either side, on
the dual of its current, is realisable. -/
theorem isRealisable_baseVector (s : Bool) {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) :
    IsRealisable X [((routeExtraction X).vacLetter ω, true)]
      fun y => (𝕋).old.coupon ω [] [((routeExtraction X).vacLetter ω, true)] y [] := by
  obtain ⟨M, rfl⟩ := EvenTableInputs.exists_vacuum_of_mem_vacua (route_fd X) (routeTyping X) hω
  have hold := (𝕋).vacuaOld s _ hω
  have oldN : (routeLetters X).bankN s M ∈ (𝕋).oldLetters := by
    rw [← routeExtraction_vacLetter X s M]; exact (routeExtraction X).letterOld s _ hω
  have act := (routeTableInputs X).tableCoupon_actual _ hold
  rw [(routeTableInputs X).couponType_vacuum s M] at act
  obtain ⟨G, σ, hσ, hG⟩ := act
  rw [routeExtraction_vacLetter X s M]
  have oldW : ∀ a ∈ [((routeLetters X).bankN s M, true)], a.1 ∈ (𝕋).oldLetters := by
    intro a ha; rw [List.mem_singleton.mp ha]; exact oldN
  have st : (routeLetters X).ActualState [((routeLetters X).bankN s M, true)]
      (fun y => (𝕋).old.coupon (EvenTableInputs.labelNumber
        (.vacuum s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) []
        [((routeLetters X).bankN s M, true)] y []) :=
    ⟨G, σ, hσ, fun o vo => hG o [] vo List.Forall₂.nil⟩
  exact Or.inl ((rangeMap_tableRail_iff (by simp) oldW _).mpr (rangeMap_of_actualState oldW st))

/-- The tensor product of the base vectors of at most one vacuum of a side is realisable. -/
theorem isRealisable_baseState (s : Bool) (o : Option ℕ) (h : ∀ ω ∈ o, ω ∈ (𝕋).vacua s) :
    IsRealisable X (baseWord X o.toList) (baseState X o.toList) := by
  cases o with
  | none => exact isRealisable_one.congr_valid fun l vl => by cases vl; rfl
  | some ω =>
    refine (isRealisable_baseVector s (h ω rfl)).congr_valid fun l vl => ?_
    obtain ⟨a, -, rfl⟩ := singleton_valid_iff.mp vl
    simp [baseState]

/-- The letters of the string of the base vectors of vacua of a bank are wires. -/
theorem baseWord_wires (vs : List ℕ) (h : ∀ ω ∈ vs, ∃ s, ω ∈ (𝕋).vacua s) :
    ∀ a ∈ baseWord X vs, a.1 ∈ (𝕋).oldLetters := by
  intro a ha
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp ha
  obtain ⟨s, hs⟩ := h ω hω
  exact (routeExtraction X).letterOld s ω hs

/-! ## Lemma 14.20 -/

/-- **Lemma 14.20(a) at the matrix of the datum: the base-vector form.** Every realisable vector `ψ` on a string `Y`
of wires based at the source one is a nonzero multiple of one base-vector form `J(β_{N'} ⊗ β_N)`, with base vectors
`β_{N'}` and `β_N` of displacement wires of the right and of the left side and a map `J` of the system (realisable,
commuting with the passages of both colours). For `ψ = 0` the map is `0`. -/
theorem realisable_baseVectorForm {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) {ψ : List ℕ → (routeLetters X).K.K} (h : IsRealisable X Y ψ) :
    ∃ ωR ∈ (𝕋).vacua true, ∃ ωL ∈ (𝕋).vacua false, ∃ J : List ℕ → List ℕ → (routeLetters X).K.K,
      IsSystemMap X (baseWord X [ωR, ωL]) Y J ∧
      ∃ c : (routeLetters X).K.K, c ≠ 0 ∧ ∀ y, Valid (𝕋).old.dim Y y →
        ψ y = c * sumOver (𝕋).old.dim (baseWord X [ωR, ωL]) (fun b => J y b * baseState X [ωR, ωL] b) := by
  rcases h with h | h
  · obtain ⟨ωR, hR, ωL, hL, J, hJ, nat, c, hc, val⟩ := exists_baseVectorForm_of_rangeMap hY based h
    exact ⟨ωR, hR, ωL, hL, J, ⟨Or.inl hJ, nat⟩, c, hc, val⟩
  · refine ⟨EvenTableInputs.labelNumber
        (.vacuum true DR.identityBankLabel : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)),
      (routeTableInputs X).vacuum_mem_vacua (route_fd X) (routeTyping X) true _,
      EvenTableInputs.labelNumber
        (.vacuum false DL.identityBankLabel : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)),
      (routeTableInputs X).vacuum_mem_vacua (route_fd X) (routeTyping X) false _,
      fun _ _ => 0, ⟨isRealisableMap_zero _ _, fun s i j _ _ y' x _ _ => ?_⟩, 1, one_ne_zero, fun y vy => ?_⟩
    · simp only [mul_zero, zero_mul]
      rw [sumOver_zeros, sumOver_zeros]
    · rw [show ψ y = 0 from h y [] ((𝕋).valid_alphabet_of_old hY vy) List.Forall₂.nil, one_mul]
      simp only [zero_mul]
      rw [sumOver_zeros]

/-- **Every box is a finite sum of base-vector forms** (law (B4) of Lemma 14.13, by Lemma 14.20(a)): a box on a
string of wires based at the source one is one base-vector form with a map of the system. -/
theorem IsRealisableBox.exists_forms {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) {ψ : List ℕ → (routeLetters X).K.K} (h : IsRealisableBox X Y ψ) :
    ∃ forms : List (List ℕ → (routeLetters X).K.K), forms.length = 1 ∧ (∀ φ ∈ forms, IsSystemForm X Y φ) ∧
      ∀ y, Valid (𝕋).old.dim Y y → ψ y = (forms.map fun φ => φ y).sum := by
  obtain ⟨ωR, hR, ωL, hL, J, ⟨hJ, nat⟩, c, -, val⟩ := realisable_baseVectorForm hY based h
  refine ⟨[ψ], rfl, fun φ hφ => ?_, fun y _ => by simp⟩
  rw [List.mem_singleton.mp hφ]
  refine ⟨some ωR, some ωL, fun y b => c * J y b, fun ω h => Option.mem_some_iff.mp h ▸ hR,
    fun ω h => Option.mem_some_iff.mp h ▸ hL, ⟨hJ.const_mul c, fun s => isNaturalMap_const_mul c (nat s)⟩,
    fun y vy => ?_⟩
  show ψ y = sumOver (𝕋).old.dim (baseWord X [ωR, ωL]) (fun b => c * J y b * baseState X [ωR, ωL] b)
  rw [val y vy, ← sumOver_mul_left]
  exact sumOver_congr _ _ fun b _ => by ring

/-- A realisable vector on a string is a base-vector form with a map of the system. -/
theorem isSystemForm_of_realisable {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) {ψ : List ℕ → (routeLetters X).K.K} (h : IsRealisable X Y ψ) :
    IsSystemForm X Y ψ := by
  obtain ⟨forms, hl, hf, hψ⟩ := IsRealisableBox.exists_forms hY based h
  obtain ⟨φ, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨oR, oL, J, hR, hL, hJ, val⟩ := hf φ (List.mem_singleton_self _)
  exact ⟨oR, oL, J, hR, hL, hJ, fun y vy => by rw [hψ y vy, ← val y vy]; simp⟩

/-- A constant times a base-vector form with a map of the system is one. -/
theorem IsSystemForm.const_mul {Y : Word} {φ : List ℕ → (routeLetters X).K.K} (h : IsSystemForm X Y φ)
    (c : (routeLetters X).K.K) : IsSystemForm X Y fun y => c * φ y := by
  obtain ⟨oR, oL, J, hR, hL, ⟨hJ, nat⟩, val⟩ := h
  refine ⟨oR, oL, fun y b => c * J y b, hR, hL, ⟨hJ.const_mul c, fun s => isNaturalMap_const_mul c (nat s)⟩,
    fun y vy => ?_⟩
  show c * φ y = sumOver (𝕋).old.dim _ (fun b => c * J y b * baseState X (oR.toList ++ oL.toList) b)
  rw [val y vy, ← sumOver_mul_left]
  exact sumOver_congr _ _ fun b _ => by ring

/-- **Lemma 14.20(b) at the matrix of the datum**: every linear combination of realisable vectors on a string `Y` of
wires based at the source one is a sum of at most `dim Y` base-vector forms with maps of the system. -/
theorem exists_systemForms_of_combination {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) {m : ℕ} (es : Fin m → List ℕ → (routeLetters X).K.K)
    (real : ∀ k, IsRealisable X Y (es k)) (κ : Fin m → (routeLetters X).K.K) {ψ : List ℕ → (routeLetters X).K.K}
    (hψ : ∀ y, Valid (𝕋).old.dim Y y → ψ y = ∑ k, κ k * es k y) :
    ∃ forms : List (List ℕ → (routeLetters X).K.K),
      forms.length ≤ (SymPlGH.Decision.Even.Cert.dimsOf (𝕋).old.dim Y).prod ∧
      (∀ φ ∈ forms, IsSystemForm X Y φ) ∧ ∀ y, Valid (𝕋).old.dim Y y → ψ y = (forms.map fun φ => φ y).sum := by
  classical
  let res : (List ℕ → (routeLetters X).K.K) →ₗ[(routeLetters X).K.K]
      (WordAssign (𝕋).old.dim Y → (routeLetters X).K.K) :=
    { toFun := fun f t => f (WordAssign.toList Y t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S : Set (WordAssign (𝕋).old.dim Y → (routeLetters X).K.K) := {v | ∃ e, IsRealisable X Y e ∧ v = res e}
  obtain ⟨Bs, hBS, hBspan, hBli⟩ := exists_linearIndependent (routeLetters X).K.K S
  have hBfin : Bs.Finite := hBli.set_finite_of_isNoetherian
  let _ : Fintype Bs := hBfin.fintype
  have hcard : Fintype.card Bs ≤ (SymPlGH.Decision.Even.Cert.dimsOf (𝕋).old.dim Y).prod := by
    have h := hBli.fintype_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card, SymPlGH.Decision.Even.Exist.card_wordAssign] at h
  have hres : res ψ = ∑ k, κ k • res (es k) := by
    funext t
    obtain ⟨y, vy, ey⟩ : ∃ y, Valid (𝕋).old.dim Y y ∧ WordAssign.toList Y t = y :=
      ⟨_, WordAssign.valid_toList Y t, rfl⟩
    simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ey]
    exact hψ y vy
  have hmem : res ψ ∈ Submodule.span (routeLetters X).K.K Bs := by
    rw [hBspan, hres]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨es k, real k, rfl⟩)
  obtain ⟨c, hsum⟩ := (Submodule.mem_span_iff_of_fintype).1 hmem
  choose e he hge using fun b : Bs => hBS b.2
  refine ⟨(Finset.univ : Finset Bs).toList.map fun b => fun y => c b * e b y, ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_univ]
    exact hcard
  · intro φ hφ
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hφ
    exact (isSystemForm_of_realisable hY based (he b)).const_mul (c b)
  · intro y vy
    obtain ⟨t, rfl⟩ := exists_wordAssign_of_valid vy
    rw [List.map_map, Finset.sum_map_toList]
    have ht := congrFun hsum t
    rw [Finset.sum_apply] at ht
    change _ = res ψ t at ht
    change res ψ t = _
    rw [← ht]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hge b]
    rfl

/-! ## (B5): the emitted vectors -/

/-- **The first emitted vector of a base-vector form is a box** (law (B5) of Lemma 14.13): for a base-vector form
`J(β_{N'} ⊗ β_N)` on `Y`, with `J` a map of the system, whose base vector `β_N` of the left side is present, and every
constant `c`, the vector `c (J(β_{N'} ⊗ ·) ⊗ 1_{N^∨})(cup of N)` on `Y N^∨` is a box. -/
theorem isRealisable_emitted {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) (oR : Option ℕ)
    (hR : ∀ ω ∈ oR, ω ∈ (𝕋).vacua true) {ω : ℕ} (hω : ω ∈ (𝕋).vacua false)
    (J : List ℕ → List ℕ → (routeLetters X).K.K) (hJ : IsSystemMap X (baseWord X (oR.toList ++ [ω])) Y J)
    (c : (routeLetters X).K.K) :
    IsRealisableBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
      fun l => c * sumOver (𝕋).old.dim (baseWord X oR.toList) (fun b =>
        J (l.take Y.length) (b ++ (l.drop Y.length).reverse) * baseState X oR.toList b) := by
  set B := baseWord X oR.toList with hBdef
  set N : Word := [((routeExtraction X).vacLetter ω, true)] with hNdef
  have hB : ∀ a ∈ B, a.1 ∈ (𝕋).oldLetters :=
    baseWord_wires _ fun ω' h' => ⟨true, hR ω' (by simpa using h')⟩
  have hN : ∀ a ∈ N, a.1 ∈ (𝕋).oldLetters := by
    intro a ha; rw [List.mem_singleton.mp ha]; exact (routeExtraction X).letterOld false ω hω
  have hBN : ∀ a ∈ B ++ N, a.1 ∈ (𝕋).oldLetters := by
    intro a ha
    rcases List.mem_append.mp ha with h' | h'
    · exact hB a h'
    · exact hN a h'
  have hw : baseWord X (oR.toList ++ [ω]) = B ++ N := List.map_append
  have par := IsRealisableMap.parallel (U := []) (V := B) (U' := N) (V' := N) (by simp) hB hN hN
    (isRealisable_baseState true oR hR) (isRealisableMap_identity N hN)
  have hJ' : IsRealisableMap X (B ++ N) Y J := hw ▸ hJ.1
  have ser := IsRealisableMap.series hBN par hJ'
  have ser' : IsRealisableMap X N Y fun o i =>
      sumOver (𝕋).old.dim B (fun b => J o (b ++ i) * baseState X oR.toList b) := by
    refine ser.congr_valid fun o i _ vi => ?_
    simp only [List.length_nil, List.drop_zero]
    rw [sumOver_append_words, ← (𝕋).sumOver_old_dim B hB]
    refine sumOver_congr _ B fun u vu => ?_
    have lu : u.length = B.length := valid_length vu
    have e : ∀ v, J o (u ++ v) * (baseState X oR.toList ((u ++ v).take B.length) *
        (if (u ++ v).drop B.length = i then 1 else 0)) =
        (J o (u ++ v) * baseState X oR.toList u) * (if v = i then 1 else 0) := by
      intro v
      rw [List.take_left' lu, List.drop_left' lu]
      ring
    rw [sumOver_congr _ N fun v _ => e v]
    exact sumOver_delta_right _ N i vi (fun v => J o (u ++ v) * baseState X oR.toList u)
  exact (IsRealisableMap.bendInput hN hY ser').const_mul c

/-- **The second emitted vector of a base-vector form is a box** (law (B5) of Lemma 14.13): for a base-vector form
`J(β_{N'} ⊗ β_N)` on `Y`, with `J` a map of the system, whose base vector `β_{N'}` of the right side is present, and
every constant `c`, the vector `c (J(· ⊗ β_N) ⊗ 1_{N'^∨})(cup of N')` on `Y N'^∨` is a box. -/
theorem isRealisable_emittedRight {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) {ω : ℕ}
    (hω : ω ∈ (𝕋).vacua true) (oL : Option ℕ) (hL : ∀ ω ∈ oL, ω ∈ (𝕋).vacua false)
    (J : List ℕ → List ℕ → (routeLetters X).K.K) (hJ : IsSystemMap X (baseWord X ([ω] ++ oL.toList)) Y J)
    (c : (routeLetters X).K.K) :
    IsRealisableBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
      fun l => c * sumOver (𝕋).old.dim (baseWord X oL.toList) (fun b =>
        J (l.take Y.length) ((l.drop Y.length).reverse ++ b) * baseState X oL.toList b) := by
  set B := baseWord X oL.toList with hBdef
  set N : Word := [((routeExtraction X).vacLetter ω, true)] with hNdef
  have hB : ∀ a ∈ B, a.1 ∈ (𝕋).oldLetters :=
    baseWord_wires _ fun ω' h' => ⟨false, hL ω' (by simpa using h')⟩
  have hN : ∀ a ∈ N, a.1 ∈ (𝕋).oldLetters := by
    intro a ha; rw [List.mem_singleton.mp ha]; exact (routeExtraction X).letterOld true ω hω
  have hNB : ∀ a ∈ N ++ B, a.1 ∈ (𝕋).oldLetters := by
    intro a ha
    rcases List.mem_append.mp ha with h' | h'
    · exact hN a h'
    · exact hB a h'
  have hw : baseWord X ([ω] ++ oL.toList) = N ++ B := List.map_append
  have par := IsRealisableMap.parallel (U := N) (V := N) (U' := []) (V' := B) hN hN (by simp) hB
    (isRealisableMap_identity N hN) (isRealisable_baseState false oL hL)
  rw [List.append_nil] at par
  have hJ' : IsRealisableMap X (N ++ B) Y J := hw ▸ hJ.1
  have ser := IsRealisableMap.series hNB par hJ'
  have ser' : IsRealisableMap X N Y fun o i =>
      sumOver (𝕋).old.dim B (fun b => J o (i ++ b) * baseState X oL.toList b) := by
    refine ser.congr_valid fun o i _ vi => ?_
    have li : i.length = N.length := valid_length vi
    rw [sumOver_append_words, ← (𝕋).sumOver_old_dim B hB]
    have e : ∀ u, Valid (𝕋).alphabet.dim N u →
        sumOver (𝕋).alphabet.dim B (fun v => J o (u ++ v) *
          ((if (u ++ v).take N.length = i.take N.length then 1 else 0) *
            baseState X oL.toList ((u ++ v).drop N.length))) =
        (if i = u then 1 else 0) * sumOver (𝕋).alphabet.dim B (fun v => J o (u ++ v) * baseState X oL.toList v) := by
      intro u vu
      have lu : u.length = N.length := valid_length vu
      rw [← sumOver_mul_left]
      refine sumOver_congr _ B fun v _ => ?_
      rw [List.take_left' lu, List.drop_left' lu, List.take_of_length_le (le_of_eq li)]
      by_cases h : u = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [sumOver_congr _ N e, MagicBlocks.sumOver_delta _ N i vi]
  exact (IsRealisableMap.bendInput hN hY ser').const_mul c

end Route

end SymPlGH.Paper.WireSystemRoute
