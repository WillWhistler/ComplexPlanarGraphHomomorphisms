module

public import SymPlGH.Even.Direct.Route.RouteOwnerSidesH
public import SymPlGH.Even.Direct.Route.RouteFamStarts
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises
public import SymPlGH.Even.Direct.Route.RouteCurrentPerms
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The sides of the owners of the route typed at the start readers of the decorated replay

Lemmas 14.34 and 14.35 (the physical rails have no starts of their own), at the typed datum of Lemma 14.24.

At the lifted letters of the route (`routeTL`), the letters of the expansion of the route, the outgoing permutations
of the words of the decorated replay, the twists of the frames of its elimination (`routeDecoTwist`) and the start
readers of the compiled state of the decorated replay at the default letters of the compressed program of an entry,
the sides of the atoms of every owner of the respelled terminal state are typed at the lift of its row in the
elimination (`routeFam_hsideH`, the hypothesis `hsideH` of `compatZ_routeS`): `routeOwner_sidesTypedH`, the dual
letters having the inverse permutation and the sort of their typed letters (`routeTL_mate`, `routeTL_dual`), the rail
letters, the strands and the bank currents the trivial permutation (`routeTL_rail`, `routeTL_strand`,
`routeLifted_σ_bankLetter`), and the start readers reading the sorts of the rail letters (`routeFam_hrailSt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Odd.Record.EvenProg SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))
  (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter) (loT : Letter → Fin (routeTDatum X).letters)
  {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
  {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
  {hreaders : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = (routeRd X).readerCount a}
  {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
  (hτ : SlotTwist (routeTL X) A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (D₀ : DecoReading (routeRd X)) (untyped : Fin (routeTDatum X).letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = (routeTDatum X).readerCount a)
  (κ : ℕ → Equiv.Perm (ClassVariant D DL DR C))

open scoped Notation.𝔭 Notation.𝓷𝓽 Notation.𝒲 Notation.calP Notation.𝓢 Notation.𝓡𝓐 Notation.𝓒 Notation.𝒸𝓌 Notation.𝒸𝓋
set_option hygiene false in
local notation "𝓡" => rdTD (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount
  ((routeDeco X p).prog (respellState p)) κ
set_option hygiene false in
local notation "𝒜" => AdmTD hτ (EvenProg.outPC (routeTL X) (routeEx X) ((routeDeco X p).words (respellState p)))
  (routeDecoTwist X (routeTL X) hpos p)
open scoped Notation.𝔑 Notation.𝔩_2 Notation.𝓈𝓉

/-- **The sides of the atoms of an owner of the route are typed at the lift of its row in the elimination, at the
start readers of the compiled state of the decorated replay** (Lemmas 14.24, 14.34 and 14.35; the hypothesis `hsideH`
of `compatZ_routeS` at the route): `routeOwner_sidesTypedH` at the lifted
letters of the route, the letters of its expansion, the outgoing permutations of the words of the decorated replay,
the twists of the frames of its elimination and the start readers at the default letters of the compressed program
of the cut graph `Sh` over the chains of `S`. Its permutation premises are those of the lifted letters of the route
(`routeTL_mate`, `routeTL_dual`, `routeTL_rail`, `routeTL_strand`, `routeLifted_σ_bankLetter`); the start readers
read the sorts of the rail letters at every lift (`routeFam_hrailSt`). -/
theorem routeFam_hsideH {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) :
    ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH (routeTL X) (routeEx X).letterOf 𝓈𝓉 (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v)
        (𝒸𝓋 v) (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [] :=
  routeOwner_sidesTypedH (X := X) (tabVOf := tabVOf) (TL := routeTL X) (lo := (routeEx X).letterOf) (tl := tl)
    (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (st := 𝓈𝓉)
    (outP := EvenProg.outPC (routeTL X) (routeEx X) ((routeDeco X p).words (respellState p)))
    (ν := routeDecoTwist X (routeTL X) hpos p) hT hprobes typed hlabels hLC hshp hcups hpos
    (labelDefault (routeEx X) (compactProg Sh (compactDecoW (respellState p) (slpChains (respellState p) S)
      (routeRecipeDatum X p).cuts)))
    rfl rfl rfl (fun _ => rfl) (routeTL_mate X) (routeTL_dual X) (routeTL_rail X) (fun s b => routeTL_strand X s b)
    (fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false)
    (routeFam_hrailSt X hT hprobes typed hlabels hLC hshp hpos hS Sh)

end Route

end SymPlGH.Record.Direct
