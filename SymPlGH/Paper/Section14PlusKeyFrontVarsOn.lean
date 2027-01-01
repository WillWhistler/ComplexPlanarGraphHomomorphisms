module

public import SymPlGH.Paper.Section14PlusKeyFrontVars
public import SymPlGH.Paper.Section14PlusKeyDiscZNamesOn

/-!
# The front numbers of a key at its front variables, at a closed text (proof of Lemma 14.36)

As the keys of `Section14PlusKeyFrontVars`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression `c`:

* `plusFrontVarNumsOn`, `PlusFrontVarsKindsOn`: the front numbers at front variables, and the readers at the front
  variables are the letters of the front;
* `plusReadsNamedOn_frontVars`: the front numbers at the front variables are numbers of runs;
* `plusKeyDiscZOn_facts_frontVars`: the facts of the disc of every key of the list of the fold with its front numbers at
  its front variables, for any valid disc whose listed discs have fronts of old letters
  (`plusKeyDiscZOn_facts_frontVars_partsAt`: for the disc of a node).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations
open Matrix SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}


section Keys

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)

variable {words : List GroupWordNode}

/-- **The front numbers at front variables**: at the position `m` of the front the number at the label coordinate
`fv[m]` of the closed expression (`plusPresNum`). -/
def plusFrontVarNumsOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c)
    (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) (fv : List ℕ) :
    t.Tuple → ℕ → ∀ a, Fin ((𝐫𝐝) a) :=
  fun z m a => plusPresNum ws t.hE hid z (fv.getD m 0) a

/-- **The readers at the front variables are the letters of the front** at their lifts: at the position `m` of a front
`ls` at the right lift `ρ`, the label coordinate `fv[m]` of the closed expression is a reader of the typed letter of
`ls[m]` at its lift. -/
def PlusFrontVarsKindsOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (ρ : Equiv.Perm 𝐕) :
    List (Fin (𝐔).letters) → List ℕ → Prop
  | [], _ => True
  | b :: w, fv => fv.getD 0 0 < Expr.arity t.E ∧
      (𝐓𝐋𝐔).kindAt 1 t.E (fv.getD 0 0) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [b] (leftLift (𝐓𝐋𝐔).σ w ρ)) b) ∧
      PlusFrontVarsKindsOn r₀ t ρ w fv.tail

set_option maxHeartbeats 4000000 in
/-- **The front numbers at the front variables are numbers of runs** (Lemmas 13.27, 14.32, 14.47; `PlusReadsNamedOn`),
when the readers at the front variables are the letters of the front at their lifts and the names of the runs at the
hidden readers are names of runs. -/
theorem plusReadsNamedOn_frontVars (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
    (hh : PlusHiddenNamed ws t.hE words dflt hid) (ρ : Equiv.Perm 𝐕) :
    ∀ (ls : List (Fin (𝐔).letters)) (fv : List ℕ), PlusFrontVarsKindsOn X r₀ t ρ ls fv →
      PlusReadsNamedOn t dflt ρ ls (plusFrontVarNumsOn X r₀ t hid fv)
  | [], _, _ => trivial
  | b :: w, fv, ⟨hj, hk, hrest⟩ => by
      refine ⟨plusPresNum_named hid hh hj b _ hk, ?_⟩
      have e : (fun z k => plusFrontVarNumsOn X r₀ t hid fv z (k + 1)) = plusFrontVarNumsOn X r₀ t hid fv.tail := by
        funext z k a
        unfold plusFrontVarNumsOn
        cases fv <;> simp
      rw [e]
      exact plusReadsNamedOn_frontVars r₀ t hid dflt hh ρ w fv.tail hrest

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at a closed text, with its front numbers at its front
variables** (Lemma 14.36, with Lemmas 13.17, 14.43, 14.47, 14.50, 14.55): as `plusKeyDiscZOn_facts_of_list`, the front
numbers of a key `k` being the numbers at its front variables `fv k`, whose readers are the letters of the front of its
disc at their lifts. -/
theorem plusKeyDiscZOn_facts_frontVars
    (fv : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → ClosedTextOn X ws c → PlusDiscKey X →
      List ℕ)
    (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
      (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
        Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
    (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (plusKinds (concreteCat X) r₀.program))
    (hold : ∀ e ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
        (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))),
      ∀ a ∈ e.1.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))))
    (hkinds : PlusFrontVarsKindsOn X r₀ t k.2.2.1
      ((k.1.front (plusKinds (concreteCat X) r₀.program)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (fv r₀ t k)) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscZOn X (plusRouteHidOn X)
        (fun r₀ {_ _} t k => plusFrontVarNumsOn X r₀ t (plusRouteHidOn X r₀ t) (fv r₀ t k))
        dfl r₀ t k (words := words)).Facts N := by
  refine plusKeyDiscZOn_facts_of_list X _ dfl r₀ t hws h hv hold hdΔ hR hN hk (fun d hd => ?_)
  obtain ⟨δ, p, ω⟩ := k
  have hfam := mem_family_of_mem_plusDiscList hk
  obtain ⟨hsub, hvδ⟩ := Disc.family_sub (plusKinds (concreteCat X) r₀.program) Δ hv _ hfam
  have hdδ := partsDen_at_sub hdΔ hsub
  rw [(plusKey_port_front_on X hws (plusRouteHidOn X r₀ t) h hdδ hvδ d hd).2]
  exact plusReadsNamedOn_frontVars X r₀ t (plusRouteHidOn X r₀ t) (dfl r₀ t)
    (plusRouteHidOn_named X r₀ t (dfl r₀ t)) ω.1 _ _ hkinds

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at a closed text, with its front numbers at its front
variables, for the disc of a node** (Lemma 14.36): `plusKeyDiscZOn_facts_frontVars` when `Δ` is the disc of a node `i`
of the record with a front of old letters. -/
theorem plusKeyDiscZOn_facts_frontVars_partsAt
    (fv : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → ClosedTextOn X ws c → PlusDiscKey X →
      List ℕ)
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
    (hΔ : (Record.partsAt (concreteCat X) leg kit r₀ i).disc = some Δ)
    (hv : Δ.Valid (plusKinds (concreteCat X) r₀.program))
    (hf : ∀ a ∈ Δ.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))))
    (hkinds : PlusFrontVarsKindsOn X r₀ t k.2.2.1
      ((k.1.front (plusKinds (concreteCat X) r₀.program)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (fv r₀ t k)) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscZOn X (plusRouteHidOn X)
        (fun r₀ {_ _} t k => plusFrontVarNumsOn X r₀ t (plusRouteHidOn X r₀ t) (fv r₀ t k))
        dfl r₀ t k (words := words)).Facts N :=
  plusKeyDiscZOn_facts_frontVars X fv dfl r₀ t hws h hv
    (fun _ he => (partsAt_plusDiscList_old (concreteCat X) leg hwo hwt hi hΔ hv hf he).1) hdΔ hR hN hk hkinds

end Keys

end SymPlGH.Paper.Section14Record
