module

public import SymPlGH.Paper.Section14PlusLegValueP
public import SymPlGH.Paper.Section14PlusDiscCOffRoot
public import SymPlGH.Paper.Section14PlusC1SeamSide
public import SymPlGH.Paper.Section14PlusC3FrontLen
public import SymPlGH.Paper.Section14PlusC1SeamRootRun
public import SymPlGH.Paper.Section14PlusC1ArrMachine
public import SymPlGH.Paper.Section14PlusDiscC1ItemsE

/-!
# The coordinates of the fronts of the discs of the disc of the root with seams, as a program (proof of Lemma 14.36)

Only the pairings on the way to a disc insert coordinates into its front: the chains of index maps of the discs of the
pruned family read the numbers of the readers and the coordinates of pairings alone (`legChainOf_pairsP`), so the
coordinate of the front at an index is printed by `legFvP` as soon as the programs of the readers are right at the
pairings of the family on the path (`frontVarsAt_legOriginP`, `legFvP_eqP`).

At the disc of the root with seams, the tokens of its symbolic disc and the lengths of the words of the program are
programs on the inputs (`coRootData_exists`), and so are the coordinates of the readers of its pairings
(`coRootCap_spec`). On the inputs `(((t, e), x), m)` of an entry `e` at the position `p` of the pruned family of the disc
of the root with seams, the program `legFvRootP` prints the coordinate `m` of the front variables of the disc at `p`
(`legFvRootP_run`, at the entries of the list: `legFvRootP_run_list`, at the closed text of the data of the root:
`legFvRootP_run_rd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

/-! ## Only pairings insert coordinates -/

section Generic

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {P : PlusData}

/-- A disc is a pairing. -/
def LegIsPair {W A : Type} (δ : Disc W A) : Prop := ∃ d L Y R a, δ = .pairing d L Y R a

variable (leaf : Disc Letter (Section14Composite.Piece P) → Bool)

mutual
/-- **The index maps of a chain inserting coordinates are those of pairings**, ancestors in the family. -/
theorem legChainOf_pairsP : ∀ (d : Disc Letter (Section14Composite.Piece P)) (pos : List Step)
    (ds : List (LegDesc Letter (Section14Composite.Piece P))) (e), e ∈ legChainOf List.length leaf pos ds d →
    ∀ k q δ, (.inr (k, q, δ) : LegDesc Letter (Section14Composite.Piece P)) ∈ e.2 →
      .inr (k, q, δ) ∈ ds ∨ ∃ q', q = pos ++ q' ∧ (δ, q') ∈ d.family ∧ LegIsPair δ
  | .local p none b, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hm
      · rcases legBodyChainOf_pairsP b pos ds e he k q δ hm with h | ⟨q', rfl, h, hp⟩
        · exact Or.inl h
        · exact Or.inr ⟨q', rfl, by simp [Disc.family, h], hp⟩
  | .local p (some l) b, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hm
      · rcases legBodyChainOf_pairsP b _ ds e he k q δ hm with h | ⟨q', rfl, h, hp⟩
        · exact Or.inl h
        · exact Or.inr ⟨Step.compR :: q', by simp, by
            simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨_, h, rfl⟩, hp⟩
  | .wrap p X chi d, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hm
      · rcases legChainOf_pairsP d _ _ e he k q δ hm with h | ⟨q', rfl, h, hp⟩
        · simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · cases h
        · exact Or.inr ⟨wrapSteps ++ q', by simp, by
            simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨_, h, rfl⟩, hp⟩
  | .bend X, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_singleton] at he
      subst he
      exact Or.inl hm
  | .pairing d L Y R a, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hm
      · have he' : e ∈ legChainOf List.length leaf (pos ++ [Step.compL])
            (ds ++ [.inr (L.length, pos, .pairing d L Y R a)]) d := by
          split_ifs at he
          · exact List.mem_of_mem_tail he
          · exact he
        rcases legChainOf_pairsP d _ _ e he' k q δ hm with h | ⟨q', rfl, h, hp⟩
        · simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact Or.inr ⟨[], by simp, by simp [Disc.family], ⟨d, L, Y, R, a, rfl⟩⟩
        · exact Or.inr ⟨Step.compL :: q', by simp, by
            simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨_, h, rfl⟩, hp⟩
  | .bendFront p d X, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hm
      · rcases legChainOf_pairsP d _ _ e he k q δ hm with h | ⟨q', rfl, h, hp⟩
        · exact Or.inl h
        · exact Or.inr ⟨bendFrontSteps ++ q', by simp, by
            simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨_, h, rfl⟩, hp⟩

/-- **The index maps of a chain of a construction (C1) inserting coordinates are those of pairings.** -/
theorem legBodyChainOf_pairsP : ∀ (b : Body Letter (Section14Composite.Piece P)) (pos : List Step)
    (ds : List (LegDesc Letter (Section14Composite.Piece P))) (e), e ∈ legBodyChainOf List.length leaf pos ds b →
    ∀ k q δ, (.inr (k, q, δ) : LegDesc Letter (Section14Composite.Piece P)) ∈ e.2 →
      .inr (k, q, δ) ∈ ds ∨ ∃ q', q = pos ++ q' ∧ (δ, q') ∈ b.family ∧ LegIsPair δ
  | .nil, _, _, e, he, _, _, _, _ => by simp [legBodyChainOf] at he
  | .disc d r, pos, ds, e, he, k, q, δ, hm => by
      simp only [legBodyChainOf, List.mem_append] at he
      rcases he with he | he
      · rcases legChainOf_pairsP d _ ds e he k q δ hm with h | ⟨q', rfl, h, hp⟩
        · exact Or.inl h
        · exact Or.inr ⟨Step.tens_l :: q', by simp, by
            simp only [Body.family, List.mem_append, List.mem_map]; exact Or.inl ⟨_, h, rfl⟩, hp⟩
      · rcases legBodyChainOf_pairsP r _ _ e he k q δ hm with h | ⟨q', rfl, h, hp⟩
        · simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · cases h
        · exact Or.inr ⟨Step.tens_r :: q', by simp, by
            simp only [Body.family, List.mem_append, List.mem_map]; exact Or.inr ⟨_, h, rfl⟩, hp⟩
  | .leg w r, pos, ds, e, he, k, q, δ, hm => by
      simp only [legBodyChainOf] at he
      rcases legBodyChainOf_pairsP r _ _ e he k q δ hm with h | ⟨q', rfl, h, hp⟩
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · exact Or.inl h
        · cases h
      · exact Or.inr ⟨Step.tens_r :: q', by simp, by
          simp only [Body.family, List.mem_map]; exact ⟨_, h, rfl⟩, hp⟩
end

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The coordinate of the front of a disc of the pruned family at an index** (`frontVarsAt_legOrigin`), where
`capC` and `capLenC` give the coordinates and the numbers of the readers of the pairings of the family before the
position alone, at their levels. -/
theorem frontVarsAt_legOriginP (capV : List Step → Disc Letter (Section14Composite.Piece P) → List ℕ)
    (sΔ : SDisc P) (Δ : Disc Letter (Section14Composite.Piece P)) (hr : DRel Cat ws sΔ Δ)
    (hc : CapFits List.length capV [] Δ) (hf : dFrontLen List.length Δ = 0) {δ : Disc Letter (Section14Composite.Piece P)}
    {p : List Step} (hm : (δ, p) ∈ discPrunedFamily leaf Δ) (capLenC : ℕ → ℕ) (capC : ℕ → ℕ → ℕ)
    (hcap : ∀ q δ', (δ', q) ∈ Δ.family → LegIsPair δ' → q <+: p → capLenC q.length = (capV q δ').length ∧
      ∀ i < (capV q δ').length, capC q.length i = (capV q δ').getD i 0)
    (m : ℕ) (hml : m < (frontVarsAt leaf capV Δ p).length) :
    (frontVarsAt leaf capV Δ p).getD m 0 = legResolve (fun _ => 0) capC
      (legOriginOf (((legWalk p (legNorm (Disc.stoks Cat ws sΔ), 0, 0, [])).2.2.2).map
        (legConv (SymPlGH.Record.Direct.CoreProg.wordLens (Cat.plusProgram ws)) capLenC)) m) := by
  have hpos : p ∈ (frontVarsOf List.length leaf capV [] [] Δ).map Prod.fst := by
    rw [map_fst_frontVarsOf_nil]
    exact List.mem_map.mpr ⟨(δ, p), hm, rfl⟩
  obtain ⟨fv, hfv⟩ := legLookup_of_mem hpos
  obtain ⟨ds, hds, hag⟩ := frontVarsAt_legChain leaf capV Δ hc hf hfv
  have hmem := legMem_of_lookup hds
  obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ :=
    legWalk_chainOf Cat ws leaf sΔ Δ hr [] [] [] [] (p, ds) hmem
  simp only [List.nil_append, List.append_nil, List.length_nil] at h1 h2 h3
  subst h1
  subst h2
  have hfa : frontVarsAt leaf capV Δ p = fv := by
    unfold frontVarsAt; rw [hfv]; rfl
  rw [hfa] at hml ⊢
  rw [h3]
  simp only
  rw [hag m hml]
  apply legEval_eq_originOf
  rw [List.forall₂_map_left_iff]
  refine (legForall₂_mem h4).imp fun r d hrd => legConv_rel Cat ws capV p _ _ r d hrd.1 ?_
  intro k q δ' hd
  obtain ⟨hrd, hdm⟩ := hrd
  subst hd
  obtain ⟨-, -, hlen, hpre⟩ := hrd
  rcases legChainOf_pairsP leaf Δ [] [] (p, ds) hmem k q δ' hdm with h | ⟨q', hq', h, hpair⟩
  · simp at h
  · simp only [List.nil_append] at hq'
    subst hq'
    exact hcap _ δ' h hpair hpre

variable {I : Type} {eI : BitEncoding I} (lensP : Program I (List ℕ) eI (listBitEncoding NB))
  (capLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (pathP : Program I (List Step) eI stepsBits)
  (mP : Program I ℕ eI NB) (capVP : Program ((I × ℕ) × ℕ) ℕ (prodBitEncoding (prodBitEncoding eI NB) NB) NB)

/-- **The program prints the coordinate of the front of a disc of the pruned family at an index** (`legFvP_eq`), where
the programs of the readers of the pairings are right at the pairings of the family before the position alone. -/
theorem legFvP_eqP {Cat : PlusCatalogue P} {ws : WordProgram}
    (capV : List Step → Disc Letter (Section14Composite.Piece P) → List ℕ) (x : I)
    {sΔ : SDisc P} {Δ : Disc Letter (Section14Composite.Piece P)} (hr : DRel Cat ws sΔ Δ)
    (hc : CapFits List.length capV [] Δ) (hf : dFrontLen List.length Δ = 0) {δ : Disc Letter (Section14Composite.Piece P)}
    {p : List Step} (hm : (δ, p) ∈ discPrunedFamily leaf Δ) (ht : toksP.run x = Disc.stoks Cat ws sΔ)
    (hp : pathP.run x = p) (hl : lensP.run x = SymPlGH.Record.Direct.CoreProg.wordLens (Cat.plusProgram ws))
    (hml : mP.run x < (frontVarsAt leaf capV Δ p).length)
    (hcap : ∀ q δ', (δ', q) ∈ Δ.family → LegIsPair δ' → q <+: p → capLenP.run (x, q.length) = (capV q δ').length ∧
      ∀ i < (capV q δ').length, capVP.run ((x, q.length), i) = (capV q δ').getD i 0) :
    (legFvP lensP capLenP toksP pathP mP capVP).run x = (frontVarsAt leaf capV Δ p).getD (mP.run x) 0 := by
  rw [legFvP_run, frontVarsAt_legOriginP leaf Cat ws capV sΔ Δ hr hc hf hm (fun c => capLenP.run (x, c))
    (fun c i => capVP.run ((x, c), i)) hcap _ hml, ht, hp, hl]

end Generic

/-! ## The positions of the legs lie in the front -/

section LegPos

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

theorem legIdW_leafCode {n : ℕ} : ∀ u : List (Fin n), idW (leafCode u) = u
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
      have ih := legIdW_leafCode (b :: w)
      rw [leafCode]
      revert ih
      generalize hl : leafCode (b :: w) = l
      rcases l with _ | ⟨w', ws⟩
      · intro ih; simp [idW] at ih
      · intro ih; rw [idW, ih]; rfl

variable {n : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (lo : Letter → Fin n)

/-- **The positions of the legs of the arrangement of a body lie in its front.** -/
theorem c1LegPosE_lt_front : ∀ (b : Body Letter (Section14Composite.Piece P)),
    ∀ m ∈ c1LegPosE (arrBodyItems Cat ws lo b) [[]], m < (b.front (plusKinds Cat ws)).length
  | .nil, m, hm => by simp [arrBodyItems, c1LegPosE, idW] at hm
  | .disc d r, m, hm => by
      simp only [arrBodyItems, c1LegPosE, List.mem_map] at hm
      obtain ⟨m', hm', rfl⟩ := hm
      have ih := c1LegPosE_lt_front r m' hm'
      simp only [Body.front, List.length_append, List.length_map]
      omega
  | .leg w r, m, hm => by
      simp only [arrBodyItems, c1LegPosE, List.mem_append, List.mem_range, List.mem_map, legIdW_leafCode,
        List.length_map] at hm
      simp only [Body.front, List.length_append]
      rcases hm with hm | ⟨m', hm', rfl⟩
      · omega
      · have ih := c1LegPosE_lt_front r m' hm'
        omega

/-- **The positions of the legs of the arrangement of the body of a local tensor lie in the front of its disc.** -/
theorem c1LegPosE_lt_front_local {pt : Word} {lam : Option (Term Letter (Section14Composite.Piece P))}
    {b : Body Letter (Section14Composite.Piece P)} {δ : Disc Letter (Section14Composite.Piece P)}
    (hδ : δ = .local pt lam b) :
    ∀ m ∈ c1LegPosE (arrBodyItems Cat ws lo b) [[]], m < (δ.front (plusKinds Cat ws)).length := by
  subst hδ
  exact c1LegPosE_lt_front Cat ws lo b

end LegPos

/-! ## The coordinates of the fronts at the disc of the root with seams -/

section Root

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
/-- The data of the expansion. -/
local notation "𝐏" => plusDataAt X (routeTyping X) (concExtra X)
/-- The stations. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The datum letters of the duals of the letters of the expansion. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

/-- The input of the run at an input `((k, x), m)`. -/
def legFvRootInP : Program (𝐉 × ℕ) (Input D) (prodBitEncoding 𝐈𝐁 NB) (InputBits D) :=
  (projectSecond _ (InputBits D)).comp (projectFirst 𝐈𝐁 NB)

/-- The position of the entry at an input `(((t, (e, ω)), x), m)`. -/
def legFvRootPathP : Program (𝐉 × ℕ) (List Step) (prodBitEncoding 𝐈𝐁 NB) stepsBits :=
  (projectFirst stepsBits _).comp ((projectSecond WB _).comp ((projectSecond NB _).comp
    ((projectFirst (discEntryBits _) (finTypeBits _)).comp ((projectSecond NB _).comp
      ((projectFirst _ (InputBits D)).comp (projectFirst 𝐈𝐁 NB))))))

/-- The index at an input `((k, x), m)`. -/
def legFvRootIdxP : Program (𝐉 × ℕ) ℕ (prodBitEncoding 𝐈𝐁 NB) NB := projectSecond 𝐈𝐁 NB

/-- The tokens of the symbolic disc with seams of the root, as a program on the inputs. -/
def legFvRootToksP : Program (Input D) (List (DTok 𝐏)) (InputBits D) (dtoksBits _) :=
  (coRootData_exists X H.concrete H.mapCosts).choose

/-- The lengths of the words of the program of the expansion, as a program on the inputs. -/
def legFvRootLensP : Program (Input D) (List ℕ) (InputBits D) LNB :=
  (coRootData_exists X H.concrete H.mapCosts).choose_spec.choose

theorem legFvRootData_spec {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (tD : PlusDiscText X Cp r)
    (hroot : tD.IsRoot' (plusSeamCands X) root) :
    ∃ Δs, DRel (concreteCat X) r.program Δs tD.Δ ∧
      (legFvRootToksP X H).run x = Disc.stoks (concreteCat X) r.program Δs ∧
      (legFvRootLensP X H).run x = wordLens ((concreteCat X).plusProgram r.program) :=
  (coRootData_exists X H.concrete H.mapCosts).choose_spec.choose_spec x r root h tD hroot

/-- **The coordinate of the front at an index of the disc of an entry at the disc of the root with seams**, as a
program on `((k, x), m)`: `legFvP` at the position of the entry `k`, the tokens and the lengths of the disc of the
root with seams of the input `x`, and the index `m`. -/
def legFvRootP : Program (𝐉 × ℕ) ℕ (prodBitEncoding 𝐈𝐁 NB) NB :=
  legFvP ((legFvRootLensP X H).comp (legFvRootInP X))
    (capLenP ((legFvRootLensP X H).comp (legFvRootInP X)) ((legFvRootToksP X H).comp (legFvRootInP X))
      (legFvRootPathP X))
    ((legFvRootToksP X H).comp (legFvRootInP X)) (legFvRootPathP X) (legFvRootIdxP X)
    (capVP ((legFvRootLensP X H).comp (legFvRootInP X)) ((legFvRootToksP X H).comp (legFvRootInP X))
      (legFvRootPathP X))

set_option maxHeartbeats 4000000 in
/-- **The front variables of a disc of the pruned family of the disc of the root with seams have the length of its
front**, at a closed expression of the expansion of its term. -/
theorem legFvRoot_length {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
      (flatten (concreteCat X) r.program ((plusSeamRootDisc X (Cp := Cp) r).term (𝐊 r))) = some (⟨[], [], E⟩, ps))
    {δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {p : List Step}
    (hm : (δ, p) ∈ discPrunedFamily (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r)) :
    (plusKeyFrontVars X r E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) p).length = (δ.front (𝐊 r)).length := by
  have hΔ' := plusRunDisc'_at_run X H h
  rw [← plusSeamRootDisc_eq X H h] at hΔ'
  obtain ⟨hP, hv, hf0, hpd, hpp, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hfit := plusCapFits X r hP hv hpd hpp hE
  have hl := frontVarsOf_length List.length (plusRunLeaf X) (plusCapV (concreteCat X) r.program (𝐡𝐝) E) [] []
    (plusSeamRootDisc X (Cp := Cp) r) hfit (by rw [dFrontLen_length (𝐊 r), hf0]; rfl)
  obtain ⟨fv, h1, h2⟩ := lookup_of_forall₂ hl (map_fst_frontVarsOf_nil _ _ _ _ _)
    (nodup_discPrunedFamily (plusRunLeaf X) _) hm
  unfold plusKeyFrontVars frontVarsAt
  rw [h1, Option.getD_some]
  exact h2.trans (dFrontLen_length (𝐊 r) δ)

set_option maxHeartbeats 4000000 in
/-- **The program prints the coordinate of the front at an index of the disc of an entry at the disc of the root with
seams** (in the proof of Lemma 14.36): at an input `x` with an outcome `(r, root)`, at a closed expression `E` of the
expansion of the term of the disc of the root with seams, at an entry `k` whose position `p` is that of a disc `δ` of
the pruned family of the disc of the root with seams, at every index `m` of the front of `δ`, the program prints the
coordinate `m` of the front variables of `δ`. -/
theorem legFvRootP_run {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
      (flatten (concreteCat X) r.program ((plusSeamRootDisc X (Cp := Cp) r).term (𝐊 r))) = some (⟨[], [], E⟩, ps))
    (k : ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎))
    {δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {p : List Step}
    (hm : (δ, p) ∈ discPrunedFamily (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r)) (hp : k.2.1.2.2.1 = p)
    (m : ℕ) (hml : m < (δ.front (𝐊 r)).length) :
    (legFvRootP X H).run ((k, x), m) =
      (plusKeyFrontVars X r E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) p).getD m 0 := by
  have hΔ' := plusRunDisc'_at_run X H h
  rw [← plusSeamRootDisc_eq X H h] at hΔ'
  obtain ⟨hP, hv, hf0, hpd, hpp, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hfit := plusCapFits X r hP hv hpd hpp hE
  let tD : PlusDiscText X Cp r := ⟨plusSeamRootDisc X (Cp := Cp) r, E, ps, hE⟩
  have hroot : tD.IsRoot' (plusSeamCands X) root := hΔ'
  obtain ⟨Δs, hDR, ht, hl⟩ := legFvRootData_spec X H h tD hroot
  have hin : (legFvRootInP X).run ((k, x), m) = x := rfl
  have hpath : (legFvRootPathP X).run ((k, x), m) = p := hp
  have hlen := legFvRoot_length X H h hE hm
  unfold plusKeyFrontVars
  refine legFvP_eqP (plusRunLeaf X) _ _ _ _ _ _ (plusCapV (concreteCat X) r.program (𝐡𝐝) E) ((k, x), m)
    (Δ := tD.Δ) hDR hfit (by rw [dFrontLen_length (𝐊 r), hf0]; rfl) hm
    (by rw [Program.comp_run, hin]; exact ht) hp (by rw [Program.comp_run, hin]; exact hl)
    (by unfold plusKeyFrontVars at hlen; rw [hlen]; exact hml) ?_
  intro q' δ' hq hpair hpre
  obtain ⟨dd, Lw, Y, Rw, a, rfl⟩ := hpair
  exact coRootCap_spec X (legFvRootToksP X H) (legFvRootLensP X H) (legFvRootInP X) (legFvRootPathP X) (𝐡𝐝)
    ((k, x), m) tD hDR ht hl hq (by rw [hpath]; exact hpre)

set_option maxHeartbeats 4000000 in
/-- **The program prints the coordinates of the front of the disc of every entry of the list at the root with seams**:
at the input `(((t, e), x), m)` of the entry `e` of the disc at `t` of the list, at every index `m` of its front. -/
theorem legFvRootP_run_list {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
      (flatten (concreteCat X) r.program ((plusSeamRootDisc X (Cp := Cp) r).term (𝐊 r))) = some (⟨[], [], E⟩, ps))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (m : ℕ)
    (hml : m < (((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).1.front (𝐊 r)).length) :
    (legFvRootP X H).run (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x), m) =
      (plusKeyFrontVars X r E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r)
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).2.1).getD m 0 := by
  have hm := plusListKey_mem_seam X H.concrete x ht
  rw [← plusSeamRootDisc_eq X H h] at hm
  exact legFvRootP_run X H h hE _ hm rfl m hml

set_option maxHeartbeats 4000000 in
/-- **The program prints the coordinates of the front of the disc of every entry of the list at the root with seams,
at the closed text of the data of the root**: the front variables at the closed expression of the data of the root of
a closed text at the input. -/
theorem legFvRootP_run_rd
    (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (hS : PlusRootStarts X H.concrete)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (m : ℕ)
    (hml : m < (((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).1.front (𝐊 r)).length) :
    (legFvRootP X H).run (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x), m) =
      (plusKeyFrontVars X r (plusRootRunOf X H.concrete rotT rotD s₁ hS x r tT).tD.E (plusRunLeaf X)
        (plusSeamRootDisc X (Cp := Cp) r) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).2.1).getD m 0 := by
  have hE := plusRootRunOf_expand X H.concrete rotT rotD s₁ hS hT
  rw [← plusSeamRootDisc_eq X H h] at hE
  exact legFvRootP_run_list X H h hE ht m hml

set_option maxHeartbeats 4000000 in
/-- **The program prints the coordinates of the front at the positions of the legs of an entry of Rule 1**: at the
entry `.local pt lam b` at `t` of the list at the root with seams, at every position `m` of a leg of the arrangement
of `b`, the coordinate `m` of the front variables of its disc at the closed text of the data of the root. -/
theorem legFvRootP_run_legs
    (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (hS : PlusRootStarts X H.concrete)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {pt : Word}
    {lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).1 = .local pt lam b) :
    ∀ m ∈ c1LegPosE (arrBodyItems (concreteCat X) r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]],
      (legFvRootP X H).run (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
          ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x), m) =
        (plusKeyFrontVars X r (plusRootRunOf X H.concrete rotT rotD s₁ hS x r tT).tD.E (plusRunLeaf X)
          (plusSeamRootDisc X (Cp := Cp) r) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).2.1).getD m 0 :=
  fun m hm => legFvRootP_run_rd X H rotT rotD s₁ hS h hT ht m
    (c1LegPosE_lt_front_local (concreteCat X) r.program _ hδ m hm)

end Root

end SymPlGH.Paper.Section14Record
