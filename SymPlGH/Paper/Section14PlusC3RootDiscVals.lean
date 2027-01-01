module

public import SymPlGH.Paper.Section14PlusC3RootDiscFacts
public import SymPlGH.Paper.Section14PlusC3RootRouteDom
public import SymPlGH.Paper.Section14PlusBendCupVals

/-!
# The values of the keys of bends and pairings at the disc of the root with seams (proof of Lemma 14.36, Rule 3)

At an outcome `(r, root)` of the run of the concrete parts and the disc `Δ'` of the node `root` with the seams, at a
closed text of the flattened term of `Δ'` whose front numbers are read at the front variables of the keys, at a tuple
naming labels whose codes lie in the route domain: the value of the key of a bend is a nonzero multiple of the unit row
of the empty port at its block, the paired parts of its cups lying on the same runs (Lemma 14.52,
`plusRootDisc'_bend_val`, `plusRootDisc'_bend_ne_zero`), and the value of the key of a pairing not marked by the readout marker is a
nonzero multiple of the value of the key of the disc it pairs (`plusRootDisc'_pair_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Decision.Even.Exist

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The readout marker of the pairings. -/
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
/-- The kit of the record. -/
local notation "𝐊𝐤" => recordKit X Cp.tagPeriod

/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The kit of loops of the expansion. -/
local notation "𝐊𝐋" => plusLoopCaps X (routeTyping X) (concExtra X)
/-- The unit rows of the stations. -/
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)

variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))


set_option maxHeartbeats 16000000 in
/-- **The value of the key of a bend at the disc of the root with seams** (Lemma 14.52, Rule 3 of the fold of Lemma
14.36): at a closed text of the flattened term of the disc with one start at every run, whose front numbers are read at
the front variables of the keys, at a tuple naming labels whose codes lie in the route domain, a nonzero multiple of the
unit row of the empty port at the block of the key. -/
theorem plusRootDisc'_bend_val {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ' : Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (𝐊𝐤) r) (plusSeamCands X) (𝐊𝐤) r root =
      some Δ')
    (t : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r))))
    (hfr : ∀ k' z, frZ r t k' z =
      plusFrontVarNumsOn X r t (plusHidOn X r t) (plusKeyFrontVars X r t.E (𝐋𝐟) Δ' k'.2.1) z)
    (hone : PlusOneStart X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r))))
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ' (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (𝐊 r)))))
    {Xw : Word} (hk : k.1 = .bend Xw) {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r) t.hE z = some ℓ)
    (hdom : PlusRouteDomAt (𝐰𝐬 r) t.hE z) :
    ∃ κ : (routeLetters X).K.K, κ ≠ 0 ∧
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r t k (words := words)).val ℓ =
        κ • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
          (routeLetters X).K.K) [] rfl k.2.2.2 := by
  obtain ⟨hpc, hv, hfront, hdΔ, hp, hsafe, -, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hP2 := plusRootDisc'_linked X H h hΔ' t.hE
  have hex := plusRootDisc'_keyData X H h hΔ' (words := words) (fun k' => frZ r t k' z) dfl t hkl
  have hfk : ∀ a ∈ k.1.front (𝐊 r), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r) _ (fun _ h => h) hv hsafe (by rw [hfront]; simp) hkl
  have hold : ∀ a ∈ Xw, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    refine hfk a ?_
    rw [hk]
    exact List.mem_append_left _ ha
  exact plusKeyDiscSum_bend_root_rd X frZ dfl r t hpc hv hfront hdΔ hp hsafe hfr hkl hk hex hz hdom
    (plusBend_frontVals_on X hpc (𝐋𝐟) hv hfront hdΔ hp hone hP2 hkl hk hold hex.choose_spec z)
    (plusBend_legVals_on X hpc (𝐋𝐟) hv hfront hdΔ hp hone hP2 hkl hk hold hex.choose_spec z)

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a bend at the disc of the root with seams is not zero** (Lemma 14.52, Rule 3 of the fold
of Lemma 14.36): at a closed text of the flattened term of the disc with one start at every run, whose front numbers
are read at the front variables of the keys, at a tuple naming labels whose codes lie in the route domain. -/
theorem plusRootDisc'_bend_ne_zero {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ' : Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (𝐊𝐤) r) (plusSeamCands X) (𝐊𝐤) r root =
      some Δ')
    (t : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r))))
    (hfr : ∀ k' z, frZ r t k' z =
      plusFrontVarNumsOn X r t (plusHidOn X r t) (plusKeyFrontVars X r t.E (𝐋𝐟) Δ' k'.2.1) z)
    (hone : PlusOneStart X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r))))
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ' (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (𝐊 r)))))
    {Xw : Word} (hk : k.1 = .bend Xw) {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r) t.hE z = some ℓ)
    (hdom : PlusRouteDomAt (𝐰𝐬 r) t.hE z) :
    (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r t k (words := words)).val ℓ ≠ 0 := by
  obtain ⟨κ, hκ, hval⟩ := plusRootDisc'_bend_val X frZ dfl H h hΔ' t hfr hone hkl hk hz hdom
  rw [hval]
  exact smul_ne_zero hκ (SymPlGH.Paper.StepsDiscs.mrow_one_nil_ne_zero (𝐌𝐋) k.2.2.2)

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing at the disc of the root with seams is a nonzero multiple of the value of the
key of the disc it pairs** (Lemma 14.52, Rule 3 of the fold of Lemma 14.36), for a pairing not marked by the readout
marker: at a closed text of the flattened term of the disc with one start at every run, whose front numbers are read
at the front variables of the keys, at a tuple naming labels whose codes lie in the route domain. -/
theorem plusRootDisc'_pair_smul {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ' : Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (𝐊𝐤) r) (plusSeamCands X) (𝐊𝐤) r root =
      some Δ')
    (t : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r))))
    (hfr : ∀ k' z, frZ r t k' z =
      plusFrontVarNumsOn X r t (plusHidOn X r t) (plusKeyFrontVars X r t.E (𝐋𝐟) Δ' k'.2.1) z)
    (hone : PlusOneStart X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r))))
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ' (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (𝐊 r)))))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : (𝐋𝐟) (.pairing da Lw Y Rw pp) = false)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r) t.hE z = some ℓ)
    (hdom : PlusRouteDomAt (𝐰𝐬 r) t.hE z) :
    ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r t k (words := words)).val ℓ =
        c • (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ := by
  obtain ⟨hpc, hv, hfront, hdΔ, hp, hsafe, -, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hP2 := plusRootDisc'_linked X H h hΔ' t.hE
  have hex := plusRootDisc'_keyData X H h hΔ' (words := words) (fun k' => frZ r t k' z) dfl t hkl
  have hkl' : (da, k.2.1 ++ [Step.compL], k.2.2) ∈
      plusDiscList Δ' (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (𝐊 r)))) := by
    have hm := mem_plusDiscList.mp hkl
    rw [hk] at hm
    rw [mem_plusDiscList, plusStations_compL X r _ da (.pairing da Lw Y Rw pp) k.2.1]
    exact ⟨discPrunedFamily_pairing_inner (𝐋𝐟) Δ' hm.1 hl, hm.2⟩
  have hex' := plusRootDisc'_keyData X H h hΔ' (words := words) (fun k' => frZ r t k' z) dfl t hkl'
  have hfam := mem_family_of_mem_plusDiscList hkl
  rw [hk] at hfam
  obtain ⟨-, -, hcase⟩ := hp _ hfam da Lw Y Rw pp rfl
  rcases hcase with ⟨qp, hpp⟩ | ⟨hnc, hpp, hYr⟩
  · exact plusKeyDiscSum_close_pair_root_rd X frZ dfl r t hpc hv hfront hdΔ hp hsafe hfr hone hP2 hkl hk hl hpp
      hex hex' hz hdom
  · exact plusKeyDiscSum_rotate_pair_root_rd X frZ dfl r t hpc hv hfront hdΔ hp hsafe hfr hone hP2 hkl hk hl hnc hpp
      hYr hex hex' hz hdom

end SymPlGH.Paper.Section14Record
