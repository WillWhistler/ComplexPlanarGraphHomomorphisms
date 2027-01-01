module

public import SymPlGH.Paper.Section14PlusKeyFacts
public import SymPlGH.Paper.Section14PlusKeyDiscOn

/-!
# The facts of the discs of the keys of the list of the fold at a closed text (proof of Lemma 14.36)

As `Section14PlusKeyFacts`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression `c` over the
program `ws` of the record `r₀` (the closed text of the expansion of a record, or of a disc):

* `plusKey_lift_eq_on`: the lift of a key is the right lift of its disc;
* `plusKey_port_front_on`, `plusKey_port_le_on`, `plusKey_lines_on`: the port and the front of the expansion at a key;
* `plusRouteHidOn`, `plusRouteHidOn_named`: the names of the runs read from the turns;
* `plusKeyDiscOn_facts_of_list`: the facts of the disc of every key of the list of the fold, for any valid disc whose
  listed discs have fronts of old letters (`plusKeyDiscOn_facts_of_list_partsAt`: for the disc of a node).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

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
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

/-- The word program of the expansion of a record is the program of the catalogue at the program of the record. -/
theorem runWs_eq_plusProgram (r₀ : Record) : runWs X Cp r₀ = (concreteCat X).plusProgram r₀.program := rfl

set_option maxHeartbeats 4000000 in
/-- **The lift of a key is the right lift of its disc** at a closed text (Lemma 13.17, Lemma 14.43): when the closed
expression of the text is the expansion of a typed term `tR` whose parts denote values, the disc of the key is the
part of `tR` at its position, and the lift of the key is the right offset of the position, then the lift of the key is
the right lift `leftLift σ W 1` of every disc standing at the position of the key. -/
theorem plusKey_lift_eq_on {ws : WordProgram} {c : CExpr (𝐔).signature} {r₀ : Record} {t : ClosedTextOn X ws c}
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    {tR : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program tR) = some (⟨[], [], t.E⟩, t.ps))
    (hd : PartsDen (concreteCat X) r₀.program tR) (ht : tR.Typed (𝐊 r₀))
    (hsub : tR.sub k.2.1 = some (k.1.term (𝐊 r₀))) (hk : k.2.2.1 = pathOffset (plusRootStepLift X r₀ tR) k.2.1) :
    ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid hidt k → k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1 := by
  intro d hdv
  subst hws
  have e := discAt_leftLift_pathOffset (𝐓𝐋𝐔).σ h hsub hd ht 1 hR hdv.2
  rw [mul_one] at e
  rw [hk]
  exact e.symm

set_option maxHeartbeats 4000000 in
/-- **The port and the front of the expansion at a key** of a closed text are those of its disc read in the letters. -/
theorem plusKey_port_front_on {ws : WordProgram} {c : CExpr (𝐔).signature} {r₀ : Record} {t : ClosedTextOn X ws c}
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀)) (d : PlusDiscAtDataOn X r₀ t) (hdv : d.Valid hidt k) :
    d.u = k.1.port.map (plusX X (routeTyping X) (concExtra X)).letterOf ∧
      d.v = (k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf := by
  subst hws
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h hdk hv
  have hx := Option.some.inj (hdv.1.symm.trans h₀)
  exact ⟨congrArg (fun x => x.1.1) hx, congrArg (fun x => x.1.2.1) hx⟩

set_option maxHeartbeats 4000000 in
/-- **The port of the expansion at a key of a closed text is bounded** by a bound of the port of its disc. -/
theorem plusKey_port_le_on {ws : WordProgram} {c : CExpr (𝐔).signature} {r₀ : Record} {t : ClosedTextOn X ws c}
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀)) {N : ℕ} (hN : k.1.port.length ≤ N) :
    ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid hidt k → d.u.length ≤ N := by
  intro d hdv
  rw [(plusKey_port_front_on X hws hidt h hdk hv d hdv).1, List.length_map]
  exact hN

set_option maxHeartbeats 4000000 in
/-- **The letters of the front of the expansion at a key of a closed text are lines** (Section 14.10, Lemma 14.50):
when the front of its disc has old letters, the letters of the selected word of the expansion at the numbers of the key,
at any lift, are typed letters of old letters, lines at every lift. -/
theorem plusKey_lines_on {ws : WordProgram} {c : CExpr (𝐔).signature} {r₀ : Record} {t : ClosedTextOn X ws c}
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) (fr : PlusDiscKey X → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) (hv : k.1.Valid (𝐊 r₀))
    (hold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames) :
    ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid hidt k → ∀ (l : Equiv.Perm 𝐕),
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums d.v (fr k)) l, (𝐌).isLine y.1 := by
  intro d hdv l y hy
  obtain ⟨l', a, ha, hya⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ l y hy
  rw [frontOfNums_letters, (plusKey_port_front_on X hws hidt h hdk hv d hdv).2] at ha
  rw [hya]
  exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l' a
    (plus_front_numbered X (routeTyping X) (concExtra X) (concreteCat X) (fun m hm => hm) hold a ha)

/-! ## The facts of the discs of the keys of the list of the fold -/

/-- **The names of the runs at the hidden readers of a closed text**: the codes read from the turns of the chains
(Lemma 14.55 (b)). -/
abbrev plusRouteHidOn (_ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c) :
    t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃) :=
  plusHiddenName ws t.hE (plusDiscTurns ws t.hE)

/-- At the closed text of the expansion of a record, the names of the runs are those of `plusRouteHid`. -/
theorem plusRouteHidOn_toOn (r₀ : Record) (t : PlusClosedText X Cp r₀) :
    plusRouteHidOn X r₀ t.toOn = plusRouteHid X r₀ t := rfl

set_option maxHeartbeats 4000000 in
/-- **The codes read from the turns of the chains name the runs** at every closed text (Lemmas 14.23, 14.47, 14.55). -/
theorem plusRouteHidOn_named {words : List GroupWordNode} (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s))) :
    PlusHiddenNamed ws t.hE words dflt (plusRouteHidOn X r₀ t) :=
  plusHiddenNamed_route

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at a closed text** (Lemma 14.36, with Lemmas 13.17,
14.43, 14.50, 14.55): let `Δ` be a valid disc whose term expands over the program `ws` of the record to the closed
expression of the text, with parts denoting values, let the discs of the list of its pruned family have fronts of old
letters, and let the ports of the discs of its family have at most `N` letters. Then at every key of the list of the
discs of the pruned family of `Δ`, with the stations at the right offsets of the steps of the term of `Δ`, the disc of
the key (at the names of the runs read from the turns) has the facts at `N`. -/
theorem plusKeyDiscOn_facts_of_list {words : List GroupWordNode}
    (fr : PlusDiscKey X → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
      (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
        Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
    (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (𝐊 r₀))
    (hold : ∀ e ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
        (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))),
      ∀ a ∈ e.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscOn X (plusRouteHidOn X) fr dfl r₀ t k (words := words)).Facts N := by
  have holdk := hold k hk
  obtain ⟨δ, p, ω⟩ := k
  have hfam := mem_family_of_mem_plusDiscList hk
  obtain ⟨hsub, hvδ⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  obtain ⟨hreach, hoff⟩ := plusKey_reached_offset X _ hk
  have hdδ := partsDen_at_sub hdΔ hsub
  have hex := plusDiscAtDataOn_exists X r₀ t (δ, p, ω) (plusRouteHidOn X r₀ t) (Δ.term (𝐊 r₀)) hR hsub hws
  refine ⟨hex, plusKeyDiscOn_facts X (plusRouteHidOn X) fr dfl r₀ t (δ, p, ω) hex N
    (plusRouteHidOn_named X r₀ t (dfl r₀ t)) hreach
    (plusKey_lift_eq_on X hws (plusRouteHidOn X r₀ t) h hR hdΔ (Disc.term_typed (𝐊 r₀) Δ hv).1 hsub hoff)
    (plusKey_port_le_on X hws (plusRouteHidOn X r₀ t) h hdδ hvδ (hN _ hfam))
    (fun d hd => plusKey_lines_on X hws (plusRouteHidOn X r₀ t) fr h hdδ hvδ holdk d hd _)⟩

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at a closed text, for the disc of a node** (Lemma
14.36): `plusKeyDiscOn_facts_of_list` when `Δ` is the disc of a node `i` of the record with a front of old letters. -/
theorem plusKeyDiscOn_facts_of_list_partsAt {words : List GroupWordNode}
    (fr : PlusDiscKey X → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
      (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
        Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
    (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) {kit : RecordKit}
    {i : ℕ} (hi : i < r₀.exprs.length) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : (Record.partsAt (concreteCat X) leg kit r₀ i).disc = some Δ) (hv : Δ.Valid (𝐊 r₀))
    (hf : ∀ a ∈ Δ.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscOn X (plusRouteHidOn X) fr dfl r₀ t k (words := words)).Facts N :=
  plusKeyDiscOn_facts_of_list X fr dfl r₀ t hws h hv
    (fun _ he => (partsAt_plusDiscList_old (concreteCat X) leg hwo hwt hi hΔ hv hf he).1) hdΔ hR hN hk

end SymPlGH.Paper.Section14Record
