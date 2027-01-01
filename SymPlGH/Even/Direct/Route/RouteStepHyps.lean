module

public import SymPlGH.Even.Direct.Lifted.LiftedStepHypsTD
public import SymPlGH.Even.Direct.Route.RouteSegWords
public import SymPlGH.Even.Direct.Route.RouteStepFacts
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The hypotheses of the steps of the lifted elimination at the route

Lemmas 14.23, 14.34, 14.36 and 14.37, read at the typed datum of the route (Lemma 14.24). At the
lifted letters of the route (`routeTL`), its typed datum letters and its untyped letters,
the input and output permutations of the words of the respelled state, the decorated reading `D₀` reading the letters
of the expansion, the runs of the ports read the letters of their words (`routeRunLetters`), the twists fix the
identity (`act_one_of_slotTwist`), the reading of the typed datum gives dual letters the starts of the letters
(`routeTD_startDual`), the address after the program reads the empty word (`routeDeco_emptyPort`) and the two ends of
every ribbon carry mirrored tags with opposite entering flags (`tagsMirror_deco`). So the hypotheses of the steps
(`routeStepHypsL`) and of the live steps (`route_live_hyps_l`) of the lifted elimination hold at the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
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
  {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
  {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
  {hreaders : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = (routeRd X).readerCount a}
  {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
  (hτ : SlotTwist (routeTL X) A act (routeRd X).readerCount hreaders τ)
  (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
  (pv : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (D₀ : DecoReading (routeRd X))
  (hcount : ∀ a, (routeRd X).readerCount (routeUntyped X (routeTyping X) a) = (routeTDatum X).readerCount a)
  (κ : ℕ → Equiv.Perm (ClassVariant D DL DR C))
  (st : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (routeRd X).letters)
  {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (wp : CExpr (routeRd X).signature → List ℕ)
  (ν : ℕ → Equiv.Perm (ClassVariant D DL DR C))

open scoped Notation.calP Notation.𝒲 Notation.𝓐
set_option hygiene false in
local notation "𝓢𝓸" => (routeDeco X p).segsOf (respellState p)
open scoped Notation.𝓔₀
set_option hygiene false in
local notation "𝓘" => EvenProg.inPC (routeTL X) (routeEx X) (routeDecoWords X p)
set_option hygiene false in
local notation "𝓞" => EvenProg.outPC (routeTL X) (routeEx X) (routeDecoWords X p)
set_option hygiene false in
local notation "𝓡" => rdTD (routeTL X) (routeEx X).letterOf tl (routeTD X (routeTyping X)).lo hτ pv D₀
  (routeUntyped X (routeTyping X)) hcount ((routeDeco X p).prog (respellState p)) κ
set_option hygiene false in
local notation "𝓦" => tdWordReader (routeTL X) (routeEx X).letterOf tl (routeTD X (routeTyping X)).lo hτ pv D₀
  (routeUntyped X (routeTyping X)) hcount ((routeDeco X p).prog (respellState p)) κ (routeEx X)
  ((routeDeco X p).words (respellState p)) wp (EvenProg.outPC (routeTL X) (routeEx X) (routeDecoWords X p))
set_option hygiene false in
local notation "𝓹𝓵" => fun (lam : Equiv.Perm (ClassVariant D DL DR C)) (q : ℕ × Bool) =>
  (permLift (portPermL (EvenProg.outPC (routeTL X) (routeEx X) (routeDecoWords X p))
    ((routeDeco X p).addrOf (respellState p)) q) lam : Equiv.Perm (ClassVariant D DL DR C))
set_option hygiene false in
local notation "𝒸𝓁" => fun _ t g =>
  (tdCl (routeTL X) (routeEx X).letterOf tl (routeTD X (routeTyping X)).lo hτ pv D₀
    (routeUntyped X (routeTyping X)) hcount ((routeDeco X p).prog (respellState p)) κ t g :
    Equiv.Perm (ClassVariant D DL DR C))
set_option hygiene false in
local notation "𝒱" => VarReadsL (EvenProg.outPC (routeTL X) (routeEx X) (routeDecoWords X p)) (VarReadTD hτ code)
set_option hygiene false in
local notation "𝒞" => VarCarriedL (d := d) (EvenProg.outPC (routeTL X) (routeEx X) (routeDecoWords X p))
  (SlotAtTD (routeTL X) (routeEx X).letterOf hτ pv D₀ ((routeDeco X p).prog (respellState p)) st d)

/-- **The hypotheses of the steps of the lifted elimination hold at the route**
(Lemmas 14.23, 14.24, 14.34, 14.36 and 14.37): at a terminal state of the route, its lifted letters, the input and
output permutations of the words of its respelled state, and a decorated reading `D₀` reading the letters of the
expansion, with the facts `I` of the typed datum of the route. -/
theorem routeStepHypsL {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (I : TDInputs (routeTL X) (routeEx X).letterOf tl (routeTD X (routeTyping X)).lo hτ pv D₀
      (routeUntyped X (routeTyping X)) ((routeDeco X p).prog (respellState p)) κ st)
    (hD₀ : D₀.lo = (routeEx X).letterOf) :
    StepHypsL (routeTL X) code act 𝓘 𝓞 (routeEx X) 𝒲 𝒫 𝓡 (AdmTD hτ 𝓞 ν) 𝓦 𝓹𝓵 𝓢𝓸 𝓔₀ 𝓐 𝒸𝓁 𝒱 𝒞 :=
  stepHypsL_td (T := routeTL X) (lo := (routeEx X).letterOf) (tl := tl) (loT := (routeTD X (routeTyping X)).lo)
    (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := routeUntyped X (routeTyping X)) (hcount := hcount) (P := 𝒫)
    (κ := κ) (st := st) (code := code) (inProgram := 𝓘) (outP := 𝓞) (X := routeEx X) (ws := 𝒲) (wp := wp) (ν := ν)
    (segs := 𝓢𝓸) (e0 := 𝓔₀) (addr := 𝓐) I (fun _ => rfl) (fun _ => rfl) rfl hD₀
    (routeRunLetters X hT hprobes typed hlabels hLC hD₀) (act_one_of_slotTwist hτ)
    (fun lab y => routeTD_startDual X I.startDual hcount _ _ _ _ lab y) (routeDeco_emptyPort X p)

/-- **The hypotheses of the live steps of the lifted elimination hold at the route** (as `routeStepHypsL`), at the
entering flags and the ranks of the runs of the respelled state. -/
theorem route_live_hyps_l {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (I : TDInputs (routeTL X) (routeEx X).letterOf tl (routeTD X (routeTyping X)).lo hτ pv D₀
      (routeUntyped X (routeTyping X)) ((routeDeco X p).prog (respellState p)) κ st)
    (hD₀ : D₀.lo = (routeEx X).letterOf) :
    LiveHypsL (routeTL X) code act 𝓘 𝓞 (routeEx X) 𝒲 𝒫 𝓡 (AdmTD hτ 𝓞 ν) 𝓹𝓵 𝓢𝓸 𝓔₀ 𝓐
      ((routeDeco X p).entOf (respellState p)) ((routeDeco X p).rrOf (respellState p)) 𝒱 𝒞 :=
  liveHypsL_td (T := routeTL X) (lo := (routeEx X).letterOf) (tl := tl) (loT := (routeTD X (routeTyping X)).lo)
    (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := routeUntyped X (routeTyping X)) (hcount := hcount) (P := 𝒫)
    (κ := κ) (st := st) (code := code) (inProgram := 𝓘) (outP := 𝓞) (X := routeEx X) (ws := 𝒲) (ν := ν)
    (segs := 𝓢𝓸) (e0 := 𝓔₀) (addr := 𝓐) I (fun _ => rfl) (fun _ => rfl) rfl hD₀
    (routeRunLetters X hT hprobes typed hlabels hLC hD₀) (act_one_of_slotTwist hτ)
    (fun lab y => routeTD_startDual X I.startDual hcount _ _ _ _ lab y) (routeDeco_emptyPort X p)
    ((routeDeco X p).entOf (respellState p)) ((routeDeco X p).rrOf (respellState p))
    (tagsMirror_deco (routeDeco X p) (respellState p)) ((routeDeco X p).entOf_dual (respellState p))

end Route

end SymPlGH.Record.Direct
