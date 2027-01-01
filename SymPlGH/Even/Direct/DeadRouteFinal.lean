module

public import SymPlGH.Even.Direct.DeadRouteTags

/-!
# The dead ends and the ports of the owners at the final states of the replay at the route

Lemmas 14.20, 14.22, 14.23 and 14.34.

The shapes of the owners at the route with their dead ends fed and their ports (`routeDead`) hold at the seed, whose
owners are completed owners with no table on the nodes of the seed plan, all of which carry ports
(`routeDead_seed`); the retirement keeps them, the owner of a retired island feeding its dead ends and sitting on the
contour ports of its tree (`routeDead_retireAll`); so the final states of the replay have them (`routeDead_final`):
no owner joins two dead input ends by a strand off the rails (`routeDeadShapes_of_dead`), and every owner has a port or
is a grouping junction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped NumberField BigOperators

/-- **The nodes of a seed plan carry ports**: the corners, the decoders, the COPY nodes, the strips, the vertex states,
the junctions of the tails and the edge coupons. -/
theorem SeedPlan.nodes_ports {K' : Type} [Field K'] [StarRing K'] (Tb : ReplayTable K') {Fld : Type} [Field Fld]
    {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons Tb ι block field)
    (nm : ℕ → ℕ → ℕ) (S : SeedPlan) : ∀ v ∈ S.nodes Tb E nm, v.2 ≠ [] := by
  have htail : ∀ (s : Bool) (rest : List ℕ) (g e : ℕ), ∀ v ∈ tailNodes Tb E s nm g e rest, v.2 ≠ [] := by
    intro s rest
    induction rest with
    | nil => intro g e v hv; simp [tailNodes] at hv
    | cons a rest ih =>
      intro g e v hv
      simp only [tailNodes, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · simp [junctionNode]
      · simp [stripNode]
      · exact ih _ _ v hv
  intro v hv
  simp only [SeedPlan.nodes, SeedPlan.gadgets, SeedPlan.others, SeedPlan.edgeNodes, List.mem_append,
    List.mem_flatMap, List.mem_map] at hv
  rcases hv with ⟨x, -, hx⟩ | ⟨x, -, y, -, rfl⟩ | ⟨e, -, rfl⟩
  · simp only [gadgetNodes, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | hx
    · simp [cornerNode]
    · simp [cornerNode]
    · simp [decoderNode]
    · simp [vstateNode]
    · simp [copyNode]
    · exact htail _ _ _ _ v hx
  · simp [SeedPlan.otherCorner, cornerNode]
  · simp [SeedPlan.edgeNode]

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **Deleting a bare detached COPY node keeps the dead ends fed and the ports** (Lemma 14.22): the
program and the owners
are kept. -/
theorem routeDead_deleteBare {s : MacroState} (wf : s.1.WellFormed) (hs : routeDead X s) :
    routeDead X ((routeTable X (routeTyping X)).deleteBareState s) :=
  hs.of_kept wf.recipes (more := []) (by simp [ReplayTable.deleteBareState, MacroState.withSubdrawing])
    fun _ hv _ _ => List.erase_subset hv

/-- **Retiring a root tree keeps the dead ends fed and the ports at the route** (Lemma 14.22): the island
tables
of the route, the island core labels of list `1`, the decoders and the vacua not of list `1`, the rails at the strands,
and no vacuum and no island label a decoder. -/
theorem routeDead_retireState {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b) {s : MacroState} (hs : routeDead X s)
    (wf : s.1.WellFormed) (t : RootTree) (ω ℓ : ℕ) (good : t.Good (routeTable X (routeTyping X)) (macroWord s.1))
    (sub : (t.nodes (routeTable X (routeTyping X))).Subperm s.1.2.2) (hℓ : ℓ ∈ t.legs)
    (hω : ω ∈ (routeTable X (routeTyping X)).vacua t.shore) :
    routeDead X ((routeTable X (routeTyping X)).retireState (routeTable X (routeTyping X)).islandLabel s t
      (Xf.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ) := by
  have core : ∀ k ∈ coreKinds (routeTable X (routeTyping X)), (routeTableSide X).NT.listOne
      (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel k) = true :=
    fun k hk => (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_core (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) _ _ hk
  have tabs := ((routeTable X (routeTyping X)).retireTables_letterSrcAt (routeCoreNodup X (routeTyping X))
    (listOne := (routeTableSide X).NT.listOne)
    fun b => core (.sl b) (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))).2.1
  have hvold := (routeTable X (routeTyping X)).vacuaOld _ ω hω
  have htr : ∀ s, (routeTable X (routeTyping X)).transportLabel ∉ (routeTable X (routeTyping X)).decoders s :=
    fun s => ((routeTable X (routeTyping X)).transportApart.2.2.2.2 s).2
  refine ⟨routeShapes_retireState X I hs.1 wf t ω ℓ good sub hℓ hω, ?_,
    hs.2.2.retireState t (Xf.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ good⟩
  exact hs.2.1.retireState wf t (Xf.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ good sub hℓ (routeListOne_old X ω hvold)
    (tabs t.shore _ _ ((I t.shore).chartRawMem ω hω))
    (fun _ => core (.sl t.shore) (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
    (fun _ => core (.dl t.shore) (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inr rfl))))))
    (fun g hg => (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_decoder
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) _ htr (good.decoders g hg))
    ⟨routeRail_strand X (routeTyping X) t.shore, routeRail_strand X (routeTyping X) t.shore⟩ (routeRail_dualLetter X)

/-- **The retirement keeps the dead ends fed and the ports at the route** (Lemma 14.22): every
deletion of a bare detached
COPY node
and every retirement of a root tree keeps them (`ReplayTable.retireRun_induction`). -/
theorem routeDead_retireAll [DecidableEq (routeLetters X).K.K]
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} (ιC : (routeLetters X).K.K →+* ℂ)
    (hιC : ∀ a, ιC (star a) = star (ιC a)) (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b)
    (cand : ∀ b, (routeTable X (routeTyping X)).IslandCandidates Xf b (I b))
    (cubes : (routeTable X (routeTyping X)).OldWordCubes)
    (apart : ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false)
    {entrance : MacroState} {M : LiveMap} (col : M.Coloured) {s : MacroState}
    (h : StateWithDetached (routeTable X (routeTyping X)) entrance M s) (hs : routeDead X s) :
    routeDead X ((routeTable X (routeTyping X)).retireAll Xf I s) := by
  obtain ⟨hostIn, legs, detached, physical, old, shape⟩ := h
  exact (routeTable X (routeTyping X)).retireRun_induction ιC hιC I cand cubes apart col
    (fun s s' => routeDead X s → routeDead X s') (fun _ h => h) (fun _ _ _ h₁ h₂ h => h₂ (h₁ h))
    (fun _ _ _ _ shape' _ hs' => routeDead_deleteBare X shape'.wellFormed hs')
    (fun _ _ _ _ t ω ℓ shape' _ hℓ good sub hω hs' =>
      routeDead_retireState X I hs' shape'.wellFormed t ω ℓ good sub hℓ hω)
    s.1.2.2.length detached s physical old shape.detached_length_le shape hs

/-- **The owners of the owner seed feed their dead ends** (Section 14): every owner of the seed is a completed
owner of the entrance on old labels, with no table. -/
theorem routeDeadFed_seed {n : ℕ} (Cp : FramedCyclicPresentation D n) {k : ℕ}
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (hseed : design.seed = seedOwnerProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
      (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G k)
    (seedTyped : ∀ x, (design.seed.run x).1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (x : Input D) :
    DeadFedShapes (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (design.seed.run x).1 := by
  have hL := colourFields_length D.presentation.leftFields
  have hR := colourFields_length D.presentation.rightFields
  have hleft : ∀ (j : Fin D.presentation.leftFields.length) (c : Fin q),
      (framedFieldsOf D false).getD j.val (fun _ => 0) c.val = D.presentation.leftFields.get j c :=
    fun j c => colourFields_getD D.presentation.leftFields j c.val c.isLt
  have hright : ∀ (j : Fin D.presentation.rightFields.length) (c : Fin q),
      (framedFieldsOf D true).getD j.val (fun _ => 0) c.val = D.presentation.rightFields.get j c :=
    fun j c => colourFields_getD D.presentation.rightFields j c.val c.isLt
  have roots := fieldRoots_of_cyclic (routeTable X (routeTyping X)) Cp (framedFieldsOf D) rfl hL hR hleft hright
  have hrun := seedOwnerProgramOf_run (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D)
    Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G k Cp.tag_period_positive roots sitesLegal_framed
    (marksBounded_of_length (framedFieldsOf D) hL hR) x x.val.property.1.1
  have hty := seedTyped x
  rw [hseed, hrun] at hty ⊢
  have statesV : ∀ v ∈ (seedPlanOf x x.val.property.1.1 seedName (seedStateOf (routeTable X (routeTyping X))
      (routeEnt X) (framedFieldsOf D) (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 x)).verts,
      v.state < (routeEnt X).fieldCount v.shore := by
    intro v hv
    obtain ⟨u, rfl⟩ := mem_seedPlanOf_verts seedName x x.val.property.1.1 _ hv
    exact (seedStateOf_spec (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D)
      Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 roots sitesLegal_framed
      (marksBounded_of_length (framedFieldsOf D) hL hR) x u).1
  intro v hv r' hr'
  obtain ⟨kk, hk, r, hn, rfl, -⟩ := SeedPlan.ownerState_owner (routeTable X (routeTyping X)) (routeEnt X) _ seedName
    hv hr'
  have hfix := SeedPlan.nodes_fixedRecipe _ statesV _ (List.getElem_mem hk) r hn
  obtain ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, rfl, hlab⟩ : ∃ lb la lc e₀ xB xA xc xIn xV w,
      r = completedOwner lb la lc e₀ xB xA xc xIn xV w ∧
        ∀ l ∈ r.labels, l ∈ (routeTable X (routeTyping X)).oldLabels := by
    rcases hfix with ⟨s, n', -, rfl⟩ | ⟨s, j, -, -, rfl⟩ | rfl
    · obtain ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h⟩ := (routeEnt X).vnodeShape s n'
      exact ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h, (routeEnt X).vnodeLabels s n'⟩
    · obtain ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h⟩ := (routeEnt X).jnShape s j
      exact ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h, (routeEnt X).jnLabels s j⟩
    · obtain ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h⟩ := (routeEnt X).edgeShape
      exact ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h, (routeEnt X).edgeLabels⟩
  have hb := hlab lb (by simp [completedOwner, completedMap, Expr.labels])
  have ha := hlab la (by simp [completedOwner, completedMap, Expr.labels])
  have hc := hlab lc (by simp [completedOwner, completedMap, Expr.labels])
  exact Expr.deadFedRecipe_completedOwner (routeListOne_old X lb hb) (routeListOne_old X la ha)
    (routeListOne_old X lc hc)

/-- **The owners of the owner seed carry ports** (Section 14): every node of the seed plan does. -/
theorem routePorts_seed {n : ℕ} (Cp : FramedCyclicPresentation D n) {k : ℕ}
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (hseed : design.seed = seedOwnerProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
      (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G k)
    (x : Input D) : PortsJunctionShapes (design.seed.run x).1 := by
  have hL := colourFields_length D.presentation.leftFields
  have hR := colourFields_length D.presentation.rightFields
  have hleft : ∀ (j : Fin D.presentation.leftFields.length) (c : Fin q),
      (framedFieldsOf D false).getD j.val (fun _ => 0) c.val = D.presentation.leftFields.get j c :=
    fun j c => colourFields_getD D.presentation.leftFields j c.val c.isLt
  have hright : ∀ (j : Fin D.presentation.rightFields.length) (c : Fin q),
      (framedFieldsOf D true).getD j.val (fun _ => 0) c.val = D.presentation.rightFields.get j c :=
    fun j c => colourFields_getD D.presentation.rightFields j c.val c.isLt
  have roots := fieldRoots_of_cyclic (routeTable X (routeTyping X)) Cp (framedFieldsOf D) rfl hL hR hleft hright
  have hrun := seedOwnerProgramOf_run (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D)
    Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G k Cp.tag_period_positive roots sitesLegal_framed
    (marksBounded_of_length (framedFieldsOf D) hL hR) x x.val.property.1.1
  rw [hseed, hrun]
  intro v hv r' hr'
  obtain ⟨kk, hk, r, hn, -, rfl⟩ := SeedPlan.ownerState_owner (routeTable X (routeTyping X)) (routeEnt X) _ seedName
    hv hr'
  exact Or.inl (by simpa using SeedPlan.nodes_ports _ _ _ _ _ (List.getElem_mem hk))

/-- **The owners of the owner seed have the shapes of the route with their dead ends fed and their ports.** -/
theorem routeDead_seed {n : ℕ} (Cp : FramedCyclicPresentation D n) {k : ℕ}
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (hseed : design.seed = seedOwnerProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
      (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G k)
    (seedTyped : ∀ x, (design.seed.run x).1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (x : Input D) : routeDead X (design.seed.run x).1 :=
  ⟨routeShapes_seed X Cp design hseed seedTyped x, routeDeadFed_seed X Cp design hseed seedTyped x,
    routePorts_seed X Cp design hseed x⟩

open scoped Classical in
/-- **The owners of the final states of the replay at the route have the shapes of the route with their dead ends fed
and their ports** (Lemmas 14.23 and 14.34): with the move identities of the replay at the route, the
invariant at the seed, and the cores of the tags 0, 2, 3 and 4 keeping it, the invariant of the route holds along the
replay (`PrefixMoves.result`); the core of tag 1 keeps it (`routeCoreDead_tag1`) and so does the retirement
(`routeDead_retireAll`). -/
theorem routeDead_final [NumberField (Fld D d)] (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
    (embedding : ScalarLedger G kG →* S.unit (Fld D d)) (faithful : Function.Injective embedding)
    (ι : Fld D d →+* (routeLetters X).K.K) [DecidableEq (routeLetters X).K.K]
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (ιC : (routeLetters X).K.K →+* ℂ) (hιC : ∀ a, ιC (star a) = star (ιC a))
    (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b)
    (cand : ∀ b, (routeTable X (routeTyping X)).IslandCandidates Xf b (I b))
    (cubes : (routeTable X (routeTyping X)).OldWordCubes)
    (apart : ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false)
    (hvac : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, (routeTyping X).listOne ω = false →
      (([] : Word), [(Xf.vacLetter ω, true)]) ∈ (routeTyping X).types ω)
    (hcl : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ([(Xf.vacLetter ω, true)],
      [((routeTable X (routeTyping X)).L.strand b, true), ((routeTable X (routeTyping X)).L.strand b, false)]) ∈
        (routeTyping X).types ((routeTable X (routeTyping X)).islandLabel
          (.cl ((routeTable X (routeTyping X)).L.strand b) 0 ((I b).chartRaw ω))))
    {Λ c : ℕ} (hc : 100 ≤ c)
    (hΛ : ∀ b, (∀ l ∈ (routeTable X (routeTyping X)).islandLabels b, l ≤ Λ) ∧
      (∀ l ∈ (routeTable X (routeTyping X)).decoders b, l ≤ Λ) ∧
        ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ω ≤ Λ ∧ Xf.vacLetter ω ≤ Λ)
    (lt : ScaleLedgers G kG)
    (hq : ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) = routeLedgerVal S embedding ι lt.q)
    {Cq : ℕ} (hqr : LedgerRep (routeLedgerVal S embedding ι) Cq
      ((routeTable X (routeTyping X)).q : (routeLetters X).K.K))
    (hc₁ : tag1GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    (hΛ₁ : (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ)
    (design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits)
    (hcore₁ : ∀ s step, (design.core 1).run (s, step) = CoreProg.tag1Core (routeTable X (routeTyping X)) lt s step)
    (hretire : ∀ M : LiveMap, M.Coloured → ∀ (entrance : MacroState) (s : DirectState MacroState G kG) step,
      StateWithDetached (routeTable X (routeTyping X)) entrance M s.1 →
      s.1.nesting.length ≤ (portList s.1.1.2.2).length →
      design.retire.run (s, step) = ((routeTable X (routeTyping X)).retireAll Xf I s.1, s.2))
    (h₀ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 0)
    (h₂ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 2)
    (h₃ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 3)
    (h₄ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 4)
    (seedTyped : ∀ x, (design.seed.run x).1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (seedAnchor : ∀ x, RouteAnchor X (design.seed.run x).1)
    (seedNumbers : ∀ x, (design.seed.run x).1.NumbersBelow ((routeTable X (routeTyping X)).numberMax Λ c
      (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x) 0))
    (seedNested : ∀ x, (design.seed.run x).1.nesting.length ≤ (portList (design.seed.run x).1.1.2.2).length)
    (seedWhiteLegs : ∀ x, ∀ i < (liveMapAt (fun x => dartShore x) x 0).count,
      (liveMapAt (fun x => dartShore x) x 0).black i = false →
        legName ((liveMapAt (fun x => dartShore x) x 0).name i) ∉ (design.seed.run x).1.1.ribbonNames)
    (seedDenotes : ∀ x, StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x 0) (design.seed.run x).1)
    (seedValue : ∀ x, ι (fieldedValue D.presentation x.val.val.val.val) =
      ι (design.factor.run x) * (ι (ledgerValue S embedding (design.seed.run x).2) *
        stateDenote (routeTable X (routeTyping X)).alphabet (design.seed.run x).1))
    (hfits : ∀ x, (routeTable X (routeTyping X)).replaySizeBound Λ c (inputMeasure (fun x => dartShore x) x)
      (2 * (trace D x).length) (design.seed.run x) ≤ design.coefficient * ((InputBits D).size x + 1) ^ design.degree)
    (seedDead : ∀ x, routeDead X (design.seed.run x).1)
    (sh₀ : RouteCoreDead X Λ c design 0) (sh₂ : RouteCoreDead X Λ c design 2)
    (sh₃ : RouteCoreDead X Λ c design 3) (sh₄ : RouteCoreDead X Λ c design 4) :
    ∀ x, routeDead X (design.replay.run x).1 := by
  have h₁ := routeCoreHalf_tag1 X lt (routeLedgerVal S embedding ι) (routeLedgerVal_injective S embedding ι faithful)
    hq hqr hc₁ hcore₁ hΛ₁
  have hcores : ∀ t, RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) t := by
    intro t
    match t with
    | 0 => exact h₀
    | 1 => exact h₁
    | 2 => exact h₂
    | 3 => exact h₃
    | 4 => exact h₄
  have hshapes : ∀ t, RouteCoreDead X Λ c design t := by
    intro t
    match t with
    | 0 => exact sh₀
    | 1 => exact routeCoreDead_tag1 X lt hcore₁
    | 2 => exact sh₂
    | 3 => exact sh₃
    | 4 => exact sh₄
  let moves : PrefixMoves S embedding ι (routeTable X (routeTyping X)) (fun x => dartShore x) design :=
    { good := fun x clock s => routeGood X Λ c (fun x => dartShore x) design x clock s ∧ routeDead X s.1
      seedGood := fun x =>
        ⟨ReplayGood.seed (seedTyped x) (seedAnchor x) (seedNumbers x) (seedNested x) (seedWhiteLegs x), seedDead x⟩
      seedDenotes := seedDenotes
      seedValue := seedValue
      step := fun x clock active cut s good den => by
        obtain ⟨g, d', v⟩ :=
          routeMove_good X ιC hιC I cand cubes apart hc hvac hcl hΛ hretire hcores x clock active cut s good.1 den
        refine ⟨⟨g, ?_⟩, d', v⟩
        obtain ⟨g₁, w₁, -⟩ := hcores cut.physicalTag x clock active cut rfl s good.1 den
        have col : (liveMapAt (fun x => dartShore x) x (clock + 1)).Coloured :=
          liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
        rw [DirectDesign.move_run, hretire _ col _ _ _ w₁ g₁.nested]
        exact routeDead_retireAll X ιC hιC I cand cubes apart col w₁
          (hshapes cut.physicalTag x clock active cut rfl s good.1 den good.2)
      fits := fun x clock s hclock good => (ReplayGood.fits good.1 hclock).trans (hfits x) }
  exact fun x => (moves.result x).1.2

/-- **No owner of a final state of the replay at the route joins two dead input ends by a strand off the rails**
(Lemma 14.34). -/
theorem routeDeadShapes_of_dead {p : MacroState} (h : routeDead X p) :
    DeadShapes (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel p :=
  h.2.1.deadShapes

end Route

end SymPlGH.Record.Direct
