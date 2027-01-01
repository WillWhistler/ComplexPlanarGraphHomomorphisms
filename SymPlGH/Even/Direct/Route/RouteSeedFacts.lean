module

public import SymPlGH.Even.Direct.Seed.SeedOwnerAnchor
public import SymPlGH.Even.Direct.Seed.SeedOwnersProgram
public import SymPlGH.Even.Direct.Seed.SeedRoots
public import SymPlGH.Even.Direct.Seed.SeedSitesFramed
public import SymPlGH.Even.Direct.Route.RouteOldLabels
public import SymPlGH.Even.Direct.Route.RouteCircleCuts
public import SymPlGH.Even.Direct.Seed.SeedLeafHistory

/-!
# The seed facts of the move identities at the route

See Lemmas 14.20 and 14.23, with Lemmas 14.3 and 14.21 (the seed).

The seed of the design at the route is the seed program with every owner on its own block, at the entrance coupons of
the seed of the route, the fields of the datum and its legal placements, the root order the tag period of a cyclic
presentation of the datum. It writes the seed state of the input (`routeSeed_run`), at the states the keys of its
sites choose (`routeSeed_states`). The fixed recipes of the entrance read old coupons, none of list `1`
(`routeEnt_fixedOne`), and they are completed owners on distinct words (`routeEnt_fixedLayout`). So the seed carries
the anchor of the route (`routeSeedAnchor`): the label invariants, no host passage, and the node clauses. Its numbers
are below the bound at the start of the run when the labels `Λ` are above `routeSeedLam`, the labels of the record and
the numbers of the word nodes of the seed program (`routeSeedNumbers`). Its nesting record lies within its ports
(`routeSeedNested`), no ribbon of it carries the leg name of a white dart (`routeSeedWhiteLegs`), and it has no circle
cut (`routeSeedCircles`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Complexity SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.Record SymPlGH.Record.Direct.SeedMap

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}

/-! ## The labels and numbers the seed reads -/

/-- The labels and numbers the seed reads: the labels of the record and the numbers of the word nodes of the seed
program, its letters and the addresses its words read. -/
def routeSeedLamList : List ℕ :=
  (routeTable X (routeTyping X)).recordLabels ++
    (seedProgram (routeTable X (routeTyping X)) (routeEnt X)).flatMap fun nd =>
      [(wordNodeCode nd).2.1, (wordNodeCode nd).2.2]

/-- **A bound on the labels and numbers the seed reads at the route** (Lemma 14.23): the sum of `routeSeedLamList`. -/
def routeSeedLam : ℕ := (routeSeedLamList X).sum

/-- Every member of the seed growth list is at most the seed growth constant. -/
theorem le_routeSeedLam {l : ℕ} (h : l ∈ routeSeedLamList X) : l ≤ routeSeedLam X := List.le_sum_of_mem h

/-- The labels of the record are at most every bound above `routeSeedLam`. -/
theorem routeSeedLam_record {Λ : ℕ} (hΛ : routeSeedLam X ≤ Λ) :
    ∀ l ∈ (routeTable X (routeTyping X)).recordLabels, l ≤ Λ :=
  fun _ hl => (le_routeSeedLam X (List.mem_append_left _ hl)).trans hΛ

/-- The numbers of the word nodes of the seed program are at most every bound above `routeSeedLam`. -/
theorem routeSeedLam_codes {Λ : ℕ} (hΛ : routeSeedLam X ≤ Λ) :
    ∀ nd ∈ seedProgram (routeTable X (routeTyping X)) (routeEnt X),
      (wordNodeCode nd).2.1 ≤ Λ ∧ (wordNodeCode nd).2.2 ≤ Λ := by
  intro nd hnd
  have hmem : ∀ a ∈ [(wordNodeCode nd).2.1, (wordNodeCode nd).2.2], a ≤ Λ := fun a ha =>
    (le_routeSeedLam X (List.mem_append_right _ (List.mem_flatMap.mpr ⟨nd, hnd, ha⟩))).trans hΛ
  exact ⟨hmem _ List.mem_cons_self, hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- **The fixed recipes of the entrance of the route read no coupon of list `1`** (Lemma 14.20): they read old
coupons, and no old label is of list `1` at the route. -/
theorem routeEnt_fixedOne : ∀ r, (routeEnt X).FixedRecipe r → ∀ c ∈ recipeTriples r,
    (routeTableSide X).NT.listOne c.1 = false := by
  intro r hr c hc
  have hl : c.1 ∈ r.labels := by
    rw [← recipeTriples_fst]
    exact List.mem_map_of_mem hc
  refine routeListOne_old X c.1 ?_
  rcases hr with ⟨s, n, -, rfl⟩ | ⟨s, j, -, -, rfl⟩ | rfl
  · exact (routeEnt X).vnodeLabels s n _ hl
  · exact (routeEnt X).jnLabels s j _ hl
  · exact (routeEnt X).edgeLabels _ hl

/-- **The fixed recipes of the entrance of the route are completed owners on distinct words** (for Lemma 14.13): the
layout of the typed entrance input the entrance coupons of the seed are chosen from. -/
theorem routeEnt_fixedLayout : (routeEnt X).FixedLayout :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (routeInputs_spec X (routeTyping X)).2))).2.2.2.2.2.2.2.1

/-! ## The seed of the design -/

variable {n : ℕ} (Cp : FramedCyclicPresentation D n)

/-- The states the keys of the sites of an input choose at the seed of the route. -/
abbrev routeSeedState (x : Input D) : PublicExteriorSite (seedGraph x) → ℕ :=
  seedStateOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D) Cp.tagPeriod
    (routeEnt_spec X).2.2.2.2.1 x

/-- The coupon fields of the seed of the route are `0` or roots of unity of order dividing the tag period. -/
theorem routeSeed_roots : FieldRoots (routeTable X (routeTyping X)) (framedFieldsOf D) Cp.tagPeriod :=
  fieldRoots_of_cyclic (routeTable X (routeTyping X)) Cp (framedFieldsOf D) rfl
    (colourFields_length D.presentation.leftFields) (colourFields_length D.presentation.rightFields)
    (fun j c => colourFields_getD D.presentation.leftFields j c.val c.isLt)
    (fun j c => colourFields_getD D.presentation.rightFields j c.val c.isLt)

/-- **The states of the seed of the route** are below the field counts of their shores, at the grades of their
sites. -/
theorem routeSeed_states (x : Input D) :
    (∀ u, routeSeedState X Cp x u < (routeEnt X).fieldCount (shoreSide u)) ∧
      ∀ u, (routeEnt X).grade (shoreSide u) (routeSeedState X Cp x u) =
        gradeOf (routeEnt X).N (siteBlacks x u).length :=
  ⟨fun u => (seedStateOf_spec (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D)
      Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 (routeSeed_roots X Cp) sitesLegal_framed
      (marksBounded_of_length (framedFieldsOf D) (colourFields_length D.presentation.leftFields)
        (colourFields_length D.presentation.rightFields)) x u).1,
    fun u => (seedStateOf_spec (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D)
      Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 (routeSeed_roots X Cp) sitesLegal_framed
      (marksBounded_of_length (framedFieldsOf D) (colourFields_length D.presentation.leftFields)
        (colourFields_length D.presentation.rightFields)) x u).2.1⟩

variable {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
  (hseed : design.seed = seedOwnerProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
    (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G kG)

include hseed in
/-- **The seed of the design writes the seed state of the input with every owner on its own block** (for Lemma 14.13),
with the empty ledger. -/
theorem routeSeed_run (x : Input D) :
    design.seed.run x = ((seedPlanOf x x.val.property.1.1 seedName (routeSeedState X Cp x)).ownerState
      (routeTable X (routeTyping X)) (routeEnt X) seedName, 1) := by
  rw [hseed]
  exact seedOwnerProgramOf_run (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D)
    Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G kG Cp.tag_period_positive (routeSeed_roots X Cp) sitesLegal_framed
    (marksBounded_of_length (framedFieldsOf D) (colourFields_length D.presentation.leftFields)
      (colourFields_length D.presentation.rightFields)) x x.val.property.1.1

include hseed in
/-- **The seed carries the anchor of the route** (the hypothesis `seedAnchor` of `routePrefixMoves`; Section 14): the
label invariants at the node tables and table sources of the route, no host passage, and the node clauses. -/
theorem routeSeedAnchor : ∀ x, RouteAnchor X (design.seed.run x).1 := by
  intro x
  rw [routeSeed_run X Cp hseed x]
  obtain ⟨states, grades⟩ := routeSeed_states X Cp x
  obtain ⟨h₁, h₂⟩ := seed_owner_anchorClauses (routeTable X (routeTyping X)) (routeEnt X) x x.val.property.1.1
    (routeSeedState X Cp x) (routeTable X (routeTyping X)).q_nonzero states grades
  exact ⟨seed_owner_routeLabels (routeTable X (routeTyping X)) (routeEnt X) x x.val.property.1.1
      (routeSeedState X Cp x) (routeTable X (routeTyping X)).q_nonzero states grades (routeEnt_fixedLayout X)
      (routeEnt_spec X).2.2.2.1 _ _ (routeEnt_fixedOne X),
    h₁, h₂.avoid, h₂.vacuumPorts, h₂.cupsOld,
    seed_owner_leafHistory (routeTable X (routeTyping X)) (routeEnt X) x x.val.property.1.1 (routeSeedState X Cp x)
      states⟩

include hseed in
/-- **The numbers of the seed are below the bound at the start of the run** (the hypothesis `seedNumbers` of
`routePrefixMoves`; Lemma 14.23) when the labels `Λ` are above the labels and numbers the seed reads. -/
theorem routeSeedNumbers {Λ c : ℕ} (hΛ : routeSeedLam X ≤ Λ) :
    ∀ x, (design.seed.run x).1.NumbersBelow ((routeTable X (routeTyping X)).numberMax Λ c
      (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x) 0) := by
  intro x
  rw [routeSeed_run X Cp hseed x]
  obtain ⟨states, grades⟩ := routeSeed_states X Cp x
  have hge := (routeTable X (routeTyping X)).numberMax_zero_ge Λ c (inputMeasure (fun x => dartShore x) x)
    (2 * (trace D x).length) ((seedPlanOf x x.val.property.1.1 seedName (routeSeedState X Cp x)).ownerState
      (routeTable X (routeTyping X)) (routeEnt X) seedName) (1 : ScalarLedger G kG)
  have h2 := two_le_seedProgram_length (routeTable X (routeTyping X)) (routeEnt X)
  have hZ := seed_owner_programLength (routeTable X (routeTyping X)) (routeEnt X) x x.val.property.1.1
    (routeSeedState X Cp x)
  have h8 : 8 ≤ 2 ^ ((seedPlanOf x x.val.property.1.1 seedName (routeSeedState X Cp x)).ownerState
      (routeTable X (routeTyping X)) (routeEnt X) seedName).1.1.length :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ _)).trans' (by norm_num)
  exact seed_owner_numbers (routeTable X (routeTyping X)) (routeEnt X) x x.val.property.1.1 (routeSeedState X Cp x)
    (routeTable X (routeTyping X)).q_nonzero states grades (by omega)
    (fun l hl => (routeSeedLam_record X hΛ l hl).trans (by omega))
    (fun nd hnd => ⟨((routeSeedLam_codes X hΛ nd hnd).1).trans (by omega),
      ((routeSeedLam_codes X hΛ nd hnd).2).trans (by omega)⟩) (by omega) (by omega)

include hseed in
/-- **The nesting record of the seed lies within its ports** (the hypothesis `seedNested` of `routePrefixMoves`;
Lemma 14.23). -/
theorem routeSeedNested :
    ∀ x, (design.seed.run x).1.nesting.length ≤ (portList (design.seed.run x).1.1.2.2).length := by
  intro x
  rw [routeSeed_run X Cp hseed x]
  obtain ⟨states, grades⟩ := routeSeed_states X Cp x
  exact seed_owner_nested (routeTable X (routeTyping X)) (routeEnt X) x x.val.property.1.1 (routeSeedState X Cp x)
    (routeTable X (routeTyping X)).q_nonzero states grades

include hseed in
/-- **No ribbon of the seed carries the leg name of a white dart of the live map** (the hypothesis `seedWhiteLegs` of
`routePrefixMoves`; Lemma 14.23). -/
theorem routeSeedWhiteLegs :
    ∀ x, ∀ i < (liveMapAt (fun x => dartShore x) x 0).count, (liveMapAt (fun x => dartShore x) x 0).black i = false →
      legName ((liveMapAt (fun x => dartShore x) x 0).name i) ∉ (design.seed.run x).1.1.ribbonNames := by
  intro x
  rw [routeSeed_run X Cp hseed x]
  exact seed_owner_whiteLegs (routeTable X (routeTyping X)) (routeEnt X) x x.val.property.1.1
    (routeSeedState X Cp x) _

include hseed in
/-- **The seed has no circle cut** (the hypothesis `hseed` of the circle cuts at the route; Lemma 14.20), so
its circle cuts are polynomially many. -/
theorem routeSeedCircles :
    PolynomiallyBoundedBy
      (fun x => circleCount (routeCutListOne X) (routeCutTsrc X) (routeCutRail X) (design.seed.run x))
      (InputBits D).size := by
  have e : (fun x => circleCount (routeCutListOne X) (routeCutTsrc X) (routeCutRail X) (design.seed.run x)) =
      fun _ => 0 := by
    funext x
    rw [routeSeed_run X Cp hseed x]
    obtain ⟨states, grades⟩ := routeSeed_states X Cp x
    rw [circleCount_eq_nodeCutSum _ _ _ (seed_owner_wellFormed (routeTable X (routeTyping X)) (routeEnt X) x
      x.val.property.1.1 (routeSeedState X Cp x) (routeTable X (routeTyping X)).q_nonzero states grades).recipes]
    exact seed_owner_nodeCutSum (routeTable X (routeTyping X)) (routeEnt X) x x.val.property.1.1
      (routeSeedState X Cp x) (routeTable X (routeTyping X)).q_nonzero states grades (routeEnt_fixedLayout X)
      (routeEnt_spec X).2.2.2.1 _ _ _ (routeEnt_fixedOne X)
  rw [e]
  exact PolynomiallyBoundedBy.const 0

end Route

end SymPlGH.Record.Direct
