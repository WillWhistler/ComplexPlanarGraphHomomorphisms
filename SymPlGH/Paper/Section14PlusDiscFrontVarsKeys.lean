module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Paper.Section14PlusDiscFamilySymbolic
public import SymPlGH.Paper.Section14PlusKeyFrontVars
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3CloseInst

/-!
# The front variables of the keys of the fold (proof of Lemma 14.36)

The front variables of a key of the list of the fold are the coordinates of the front of its disc, fixed from the
outermost disc inwards (`frontVarsOf`, with the coordinates `plusCapV` of the readers of the pairings), looked up at the
position of the key (`plusKeyFrontVars`). The readers at the front variables of a key are the letters of the front of its
disc at their lifts (`PlusFrontVarsKinds`, `plusFrontVarsKinds_keys`): the lift of a key is the right offset of its
position (Lemma 14.44), and there the readers of every pairing carry the letters it pairs.

* `lookup_of_forall₂`: looking up a position of the pruned family in a related list with the same positions;
* `frontVarsAt`, `frontVarsAt_kinds`: the coordinates of the front of the disc at a position of the pruned family, whose
  readers are the letters of its front at their lifts;
* `plusFrontVarsKinds_iff`: `PlusFrontVarsKinds` is `FrontKinds` at the closed expression of the text;
* `plusKeyFrontVars`, `plusFrontVarsKinds_keys`: **the readers at the front variables of every key are the letters of
  the front of its disc at their lifts**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record LiftedLetters
open SymPlGH.Record.Direct
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured SymPlGH.Paper.StepsDirections
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Looking up a position of the pruned family -/

section Lookup

variable {D β : Type} {R : List Step × β → D × List Step → Prop}

/-- **Looking up a position of the pruned family** in a related list with the same positions, the positions distinct,
gives the entry related to the disc there. -/
theorem lookup_of_forall₂ : ∀ {l : List (List Step × β)} {l' : List (D × List Step)},
    List.Forall₂ R l l' → l.map Prod.fst = l'.map Prod.snd → (l'.map Prod.snd).Nodup →
    ∀ {δ : D} {p : List Step}, (δ, p) ∈ l' → ∃ fv, l.lookup p = some fv ∧ R (p, fv) (δ, p)
  | _, _, .nil, _, _, _, _, hm => by simp at hm
  | a :: l, b :: l', .cons hab hrest, hpos, hnd, δ, p, hm => by
      simp only [List.map_cons, List.cons.injEq] at hpos
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | hm'
      · refine ⟨a.2, ?_, ?_⟩
        · simp [List.lookup, hpos.1]
        · obtain ⟨a1, a2⟩ := a
          simp only at hpos
          rw [hpos.1] at hab
          exact hab
      · have hne : a.1 ≠ p := by
          rw [hpos.1]
          intro he
          exact hnd.1 (he ▸ List.mem_map.mpr ⟨(δ, p), hm', rfl⟩)
        obtain ⟨fv, h1, h2⟩ := lookup_of_forall₂ hrest hpos.2 hnd.2 hm'
        refine ⟨fv, ?_, h2⟩
        obtain ⟨a1, a2⟩ := a
        have : (p == a1) = false := by simpa [beq_iff_eq] using fun h => hne h.symm
        simp [List.lookup, this, h1]

end Lookup

/-! ## The coordinates of the front at a position -/

section At

variable {L : ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (TL : LiftedLetters RD n H) {S : CouponSignature n} {u v : List (Fin n)} (E : Expr S u v) (r₀ : H)
  {W A : Type} (K : Kinds W A) (lo : W → Fin n) (leaf : Disc W A → Bool) (capV : List Step → Disc W A → List ℕ)

/-- **The coordinates of the front of the disc at the position `p`** of the pruned family of `Δ`. -/
def frontVarsAt (Δ : Disc W A) (p : List Step) : List ℕ :=
  ((frontVarsOf List.length leaf capV [] [] Δ).lookup p).getD []

/-- **The readers at the coordinates of the front of the disc at a position of the pruned family are the letters of
its front at their lifts**, under the hypotheses of `frontVarsOf_kinds`. -/
theorem frontVarsAt_kinds (Δ : Disc W A) (hv : Δ.Valid K) (hfront : Δ.front K = [])
    (hc : CapKinds TL E r₀ K lo (Δ.term K) capV [] Δ) {δ : Disc W A} {p : List Step}
    (hm : (δ, p) ∈ discPrunedFamily leaf Δ) :
    FrontKinds TL E r₀ (plusRho K TL.σ lo (Δ.term K) r₀ p) ((δ.front K).map lo) (frontVarsAt leaf capV Δ p) := by
  have h := frontVarsOf_kinds leaf Δ hv hfront hc
  obtain ⟨fv, h1, h2⟩ := lookup_of_forall₂ h (map_fst_frontVarsOf_nil _ _ _ _ Δ)
    (nodup_discPrunedFamily leaf Δ) hm
  unfold frontVarsAt
  rw [h1, Option.getD_some]
  exact h2

end At

/-! ## The keys of the fold -/

section Keys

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
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The datum letters of the duals of the letters of the expansion. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

/-- **`PlusFrontVarsKinds` is `FrontKinds` at the closed expression of the text**, read at the lift `1`. -/
theorem plusFrontVarsKinds_iff (r₀ : Record) (t : PlusClosedText X Cp r₀) (ρ : Equiv.Perm 𝐕) :
    ∀ (ls : List (Fin (𝐔).letters)) (fv : List ℕ),
      PlusFrontVarsKinds X r₀ t ρ ls fv ↔ FrontKinds (𝐓𝐋𝐔) t.E 1 ρ ls fv
  | [], _ => Iff.rfl
  | b :: w, fv => by
      simp only [PlusFrontVarsKinds, FrontKinds]
      rw [plusFrontVarsKinds_iff r₀ t ρ w fv.tail]

/-- **The front variables of a key**: the coordinates of the front of its disc at its position, in the pruned family of
the disc `Δ` whose term expands to the closed expression `E`. -/
def plusKeyFrontVars (r₀ : Record) {u v : List (Fin (𝐔).letters)} (E : Expr (𝐔).signature u v)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    (Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step) :
    List ℕ :=
  frontVarsAt leaf (plusCapV (concreteCat X) r₀.program (𝐡𝐝) E) Δ p

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)

set_option maxHeartbeats 4000000 in
/-- **The readers at the front variables of every key are the letters of the front of its disc at their lifts**
(Lemmas 13.17, 14.44, in the proof of Lemma 14.36): for a valid disc of parts `Δ` with empty front, whose parts denote
values and whose pairings are closings or rotations, with its term expanded to the closed expression of the text, every
key of the list of the fold satisfies `PlusFrontVarsKinds` at its lift, the letters of the front of its disc, and its
front variables. -/
theorem plusFrontVarsKinds_keys (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    PlusFrontVarsKinds X r₀ t k.2.2.1 ((k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) := by
  obtain ⟨δ, p, ω⟩ := k
  have hmem := (mem_plusDiscList.mp hk).1
  have hoff := (plusKey_reached_offset X _ hk).2
  have hcap : ∀ w, (plusX X (routeTyping X) (concExtra X)).cap w =
      some (readCap (plusLo X (routeTyping X) (concExtra X))
        (letterCapOf (plusLo X (routeTyping X) (concExtra X)) (𝐡𝐝)) w) := fun w =>
    congrArg some (wordCapAt_noRail w)
  have hc := plusCapKinds (concreteCat X) r₀.program (𝐡𝐝) hcap (𝐓𝐋𝐔)
    (fun a => routeLifted_σ_lo_dual (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
      (tablePerm_dual D DL DR C X.fixed X.finite) a) h hv hd hp hR 1
  have hk' := frontVarsAt_kinds (𝐓𝐋𝐔) t.E 1 (𝐊 r₀) (plusX X (routeTyping X) (concExtra X)).letterOf leaf _ Δ hv
    hfront hc hmem
  rw [plusFrontVarsKinds_iff]
  have hρ : plusRho (𝐊 r₀) (𝐓𝐋𝐔).σ (plusX X (routeTyping X) (concExtra X)).letterOf (Δ.term (𝐊 r₀)) 1 p = ω.1 := by
    rw [hoff]; exact mul_one _
  rw [← hρ]
  exact hk'

end Keys

end SymPlGH.Paper.Section14Record
