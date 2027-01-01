module

public import SymPlGH.Paper.Section14CompositeSeamRel
public import SymPlGH.Paper.Section14PlusDiscFrontVarsRoot

/-!
# The disc of the root with seams inserted: its front, its parts and its pairings (proof of Lemma 14.36)

Let `Δ'` be the disc `D⁺` of the root of a closed record with seams inserted (`SeamRel`): local tensors in their ports
(C1) put before some discs, with the property `Q`. Then, as for `D⁺` (`discAt_valid`, `discAt_front_nil`,
`discAt_plusPairings`), `Δ'` is valid, its front is empty, its parts denote their values on listed letters when the
local tensors of the seams do, and its pairings are closings or rotations. So the readers at the front variables of
every key of the list of the fold of `Δ'` are the letters of the front of its disc at their lifts.

* `seamRoot_valid`, `seamRoot_front_nil`, `seamRoot_partsDen`, `seamRoot_plusPairings`: the hypotheses on the disc;
* `plusFrontKinds_keys_on`: the readers at the front variables of the keys of a valid disc of parts with empty front, at
  the closed expression of the expansion of its term over any word program;
* `plusFrontKinds_keys_seam`: **the readers at the front variables of the keys of `Δ'`**, at the closed expression of
  the expansion of the term of `Δ'`;
* `plusFrZ_station`: numbers read at the position of a key do not depend on its station.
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
open SymPlGH.Decision.Even.Exist

section Disc

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record}
  {Q : Term Letter (Section14Composite.Piece P) → Prop} {root : ℕ} {Δ Δ' : Disc Letter (Section14Composite.Piece P)}

/-- **The disc of a node with seams inserted is valid** (C1)–(C3). -/
theorem seamRoot_valid (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hroot : root < r.exprs.length) (hΔ : Record.discAt Cat leg K r root = some Δ)
    (hrel : SeamRel (plusKinds Cat r.program) Q Δ' Δ) : Δ'.Valid (plusKinds Cat r.program) :=
  hrel.valid (discAt_valid H hnc hroot hΔ)

/-- **The disc of the root with seams inserted has the empty front.** -/
theorem seamRoot_front_nil (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hroot : root < r.exprs.length) (htgt : (nodeValue K r root).tgt = [])
    (hΔ : Record.discAt Cat leg K r root = some Δ) (hrel : SeamRel (plusKinds Cat r.program) Q Δ' Δ) :
    Δ'.front (plusKinds Cat r.program) = [] := by
  rw [hrel.front]
  exact discAt_front_nil H hnc hrot hroot htgt hΔ

/-- **The parts of the disc of a node with seams inserted denote their values** on listed letters, when those of the
local tensors of the seams do. -/
theorem seamRoot_partsDen (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hroot : root < r.exprs.length) (hΔ : Record.discAt Cat leg K r root = some Δ)
    (hrel : SeamRel (plusKinds Cat r.program) Q Δ' Δ) (hQ : ∀ l, Q l → PartsDen Cat r.program l) :
    PartsDen Cat r.program (Δ'.term (plusKinds Cat r.program)) := by
  have hd := ((nodes_val H hnc hrot root hroot).1 Δ (by rw [← Record.discAt_eq]; exact hΔ)).1
  exact hrel.termGood (pa := fun a : Section14Composite.Piece P => CDen (Cat.plusProgram r.program) a.expr (pieceVal (Cat.plusProgram r.program) a) ∧
      Cat.Listed a.src ∧ Cat.Listed a.tgt) (pi := Cat.Listed) (fun l hl => hQ l hl) (fun _ h => absurd h List.not_mem_nil) hd

/-- **The pairings of the disc of a node with seams inserted** are closings or rotations, with listed outer strings. -/
theorem seamRoot_plusPairings (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hroot : root < r.exprs.length) (hΔ : Record.discAt Cat leg K r root = some Δ)
    (hrel : SeamRel (plusKinds Cat r.program) Q Δ' Δ) : PlusPairings Cat r.program Δ' := by
  intro e' he' d Lw Y Rw a hx
  obtain ⟨e, he, a₀, hx₀, -⟩ := hrel.pairing_mem e' he' d Lw Y Rw a hx
  exact discAt_plusPairings H hnc hrot hroot hΔ e he a₀ Lw Y Rw a hx₀

end Disc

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
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)

/-- **Numbers read at coordinates of the position of a key do not depend on its station**: front numbers `F` read at
the position `k.2.1` of a key `k` alone agree at the keys of one disc and one position at one lift at all stations
(the hypothesis `hfr` of the vanishing of the inner disc of a wrap). -/
theorem plusFrZ_station {Tx : Record → Type} {β : Type} (F : (r₀ : Record) → Tx r₀ → List Step → β) (r₀ : Record)
    (t : Tx r₀) (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ρ : Equiv.Perm 𝐕) (c c₀ : Fin (𝐌).blocks) :
    (fun r₀ t (k : PlusDiscKey X) => F r₀ t k.2.1) r₀ t (δ, p, (ρ, c)) =
      (fun r₀ t (k : PlusDiscKey X) => F r₀ t k.2.1) r₀ t (δ, p, (ρ, c₀)) := rfl

set_option maxHeartbeats 4000000 in
/-- **The readers at the front variables of every key of a valid disc of parts with empty front**, whose parts denote
values and whose pairings are closings or rotations, at the closed expression `E` of the expansion of its term over a
word program `ws` (Lemmas 13.17, 14.44, in the proof of Lemma 14.36): every key of the list of the fold has, at the
coordinates of its front, the letters of the front of its disc at their lifts from its lift. -/
theorem plusFrontKinds_keys_on (r₀ : Record) {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ) {E : Expr (𝐔).signature [] []} {ps : List ℕ}
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], E⟩, ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    FrontKinds (𝐓𝐋𝐔) E 1 k.2.2.1 ((k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (plusKeyFrontVars X r₀ E leaf Δ k.2.1) := by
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
  have hk' := frontVarsAt_kinds (𝐓𝐋𝐔) E 1 (𝐊 r₀) (plusX X (routeTyping X) (concExtra X)).letterOf leaf _ Δ hv
    hfront hc hmem
  have hρ : plusRho (𝐊 r₀) (𝐓𝐋𝐔).σ (plusX X (routeTyping X) (concExtra X)).letterOf (Δ.term (𝐊 r₀)) 1 p = ω.1 := by
    rw [hoff]; exact mul_one _
  rw [← hρ]
  exact hk'

set_option maxHeartbeats 4000000 in
/-- **The readers at the front variables of every key of the disc of the root with seams inserted are the letters of
the front of its disc at their lifts** (Lemmas 13.17, 14.43, 14.44, in the proof of Lemma 14.36): at the disc `D⁺` of
the root of a closed record with seams inserted whose local tensors denote their values, at the closed expression `E`
of the expansion of its term. -/
theorem plusFrontKinds_keys_seam (r₀ : Record) {dimE : ℕ → ℕ} {K : RecordKit}
    {wk : ℕ → Word} {m : ℕ} {leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature}
    (H : ValueHyps (concreteCat X) dimE K wk m leg r₀) (hnc : NoColourLegs (concreteCat X) K r₀)
    (hrot : RotLaws (concreteCat X) dimE K) {root : ℕ} (hroot : root < r₀.exprs.length)
    (htgt : (nodeValue K r₀ root).tgt = [])
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Q : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Prop}
    {Δ Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : Record.discAt (concreteCat X) leg K r₀ root = some Δ) (hrel : SeamRel (𝐊 r₀) Q Δ' Δ)
    (hQ : ∀ l, Q l → PartsDen (concreteCat X) r₀.program l) {E : Expr (𝐔).signature [] []} {ps : List ℕ}
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
      (flatten (concreteCat X) r₀.program (Δ'.term (𝐊 r₀))) = some (⟨[], [], E⟩, ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ' leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ'.term (𝐊 r₀))))) :
    FrontKinds (𝐓𝐋𝐔) E 1 k.2.2.1 ((k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (plusKeyFrontVars X r₀ E leaf Δ' k.2.1) :=
  plusFrontKinds_keys_on X r₀ H.pieces leaf (seamRoot_valid H hnc hroot hΔ hrel)
    (seamRoot_front_nil H hnc hrot hroot htgt hΔ hrel) (seamRoot_partsDen H hnc hrot hroot hΔ hrel hQ)
    (seamRoot_plusPairings H hnc hrot hroot hΔ hrel) hR hk

end Keys

end SymPlGH.Paper.Section14Record
