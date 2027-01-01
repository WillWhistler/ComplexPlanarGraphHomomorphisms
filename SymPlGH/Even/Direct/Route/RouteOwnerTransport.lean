module

public import SymPlGH.Even.Direct.Route.RouteNodesInputs
public import SymPlGH.Even.Direct.TransportInputsDen
public import SymPlGH.Even.Direct.Lifted.LiftedTableAtoms
public import SymPlGH.Even.Direct.Route.RouteTransportUnsummed
public import SymPlGH.Even.Direct.Route.RouteOwnerEntries
public import SymPlGH.Even.Direct.LetterFitKinds
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The inputs of the transports of the owners of the route are their sources

Lemmas 14.36 and 14.37 (Section 14, the decorated input words of the transports), at
the typed datum of Section 13 and Lemma 14.37. At every transport of an owner of the respelled terminal
state of the route, the source is a travelling word of old letters followed by a bank current, so it has no summed
letter (`routeTableSide_entries_respell`, `routeSm_transport_source`); the source segments are typed at the running
lifts of their letters from the left lift of the word (`sidesTypedLL_at`) and have one letter each, so the reader of
the inputs reads the source side of the coupon (`transportValue_typedInputReader`). This is the premise `htrV` of
`routeOwner_inputsOK` (`routeOwner_transportValue`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

without_info_trees
local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (TL : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr (routeRd X).signature → H)
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (sm : Fin (routeRd X).letters → Bool)

without_info_trees
open scoped Notation.𝔭
without_info_trees
open scoped Notation.𝔇
without_info_trees
open scoped Notation.𝓷𝓽
without_info_trees
open scoped Notation.𝒲
without_info_trees
open scoped Notation.calP
without_info_trees
open scoped Notation.𝓢
without_info_trees
open scoped Notation.𝓐
without_info_trees
open scoped Notation.𝓡𝓐
without_info_trees
open scoped Notation.𝓒
without_info_trees
open scoped Notation.𝓔₀
without_info_trees
open scoped Notation.𝓁
without_info_trees
open scoped Notation.«𝑒»
without_info_trees
open scoped Notation.«𝑠»
without_info_trees
open scoped Notation.𝒦
without_info_trees
open scoped Notation.𝓈𝓉_2
without_info_trees
open scoped Notation.𝓡_2
without_info_trees
open scoped Notation.𝓦
without_info_trees
open scoped Notation.𝒜_2
without_info_trees
open scoped Notation.𝒱
without_info_trees
open scoped Notation.𝒞
without_info_trees
open scoped Notation.𝓅𝓁
without_info_trees
open scoped Notation.𝒯𝒱
without_info_trees
open scoped Notation.𝒸𝓌
without_info_trees
open scoped Notation.𝒸𝓋
without_info_trees
open scoped Notation.𝔑_2
without_info_trees
open scoped Notation.𝔩_3
without_info_trees
open scoped Notation.ℛ𝒟
without_info_trees
open scoped Notation.ℭ

without_info_trees
open scoped Notation.𝓉𝓇
without_info_trees
set_option hygiene false in
local notation "𝒾𝓋" => typedInputReader TL (routeEx X).letterOf hreaders ((routeDeco X p).prog (respellState p))
  (typedDecoProgram TL (routeEx X).letterOf tl ((routeDeco X p).prog (respellState p)))
  (tdReading D₀ loT untyped hcount (fun h => (pv h).left) ((routeDeco X p).prog (respellState p)) act κ) inProgram 𝓡
  (fun x => x.left)

/-- **The input of every transport of an owner of the route is its source** (Lemmas 14.36 and 14.37; the premise
`htrV` of `routeOwner_inputsOK` at the reader of the inputs `typedInputReader`): the source of a transport has no
summed letter, and the reader of the inputs reads it with the letters and the positions of the source side of the
coupon at its lift. -/
theorem routeOwner_transportValue [RT.PrincipalReaders] {p : MacroState}
    (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (I : TDInputs TL (routeEx X).letterOf tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ 𝓈𝓉)
    (hin : ∀ c, inProgram c = wordPerm TL.σ (inLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    (hout : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    (hsmR : ∀ a, RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false → sm a = false)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) (𝒯𝒱 𝔭 v) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hsideH : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH TL (routeEx X).letterOf 𝓈𝓉 (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [])
    (hun : ∀ x, RT.readerCount x = (routeRd X).readerCount (untyped x)) :
    ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M), AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      AtAtomsL outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (TransportValueL outP (routeEx X) 𝒲 sm 𝓷𝓽 𝓡𝓐 𝓢 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) 𝓉𝓇 𝒾𝓋
          (untypeSel (routeRd X).readerCount untyped hun))
        (𝔩 v.2) recipe 0 0 [] := by
  intro b v hv hNB recipe hrc leaf fr hA'
  obtain ⟨hW, hA, hsrc, -⟩ := howner v hv recipe hrc
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hPW : ∀ a, (segDecoWord 𝒫 (𝓢 a)).map Prod.fst = (𝒲).word a := fun a => by
    rw [routeSegWords X hT hprobes typed hlabels hLC a]
    exact hws a
  have hone := (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes.oneLetter
  have hside := sidesTypedLL_at
    (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
    (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
    (st := 𝓈𝓉) (X := routeEx X) (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐) (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v)
    (cv := 𝒸𝓋 v) (outP := outP) rfl hout leaf fr recipe (𝔩 v.2) 0 0 []
    (hsideH b v hv hNB recipe hrc leaf fr hA')
  refine atAtomsL_of_inv outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) _
    (fun ρ r offW offV ms =>
      SidesTypedLL TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ 𝓈𝓉 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) outP
        (capLiftR outP) (AccTerm.eval leaf fr) ρ r offW offV ms ∧
      ms.length = (r.segSrc 𝓢 𝓡𝓐).length ∧ WordsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 r ∧
      AtomsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (𝒯𝒱 𝔭 v) (routeRail X) TableOK r offW offV ms ∧
      ∀ c ∈ recipeTriples r, c ∈ recipeTriples recipe)
    (fun ρ f g offW offV ms h => by
      obtain ⟨hs, hl, ⟨hWf, hWg, hkey⟩, hAt, htr⟩ := h
      refine ⟨⟨hs.1, hl, hWf, hAt.1, fun c hc => htr c (List.mem_append_left _ hc)⟩,
        ⟨hs.2, ?_, hWg, hAt.2, fun c hc => htr c (List.mem_append_right _ hc)⟩⟩
      erw [length_memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (𝒯𝒱 𝔭 v) (routeRail X) 𝒫 (routeEx X) 𝒦 TableOK f offW offV ms hWf
        hAt.1 hl, length_eq_of_key hkey])
    (fun ρ f g offW offV ms h => by
      obtain ⟨hs, hl, ⟨hWf, hWg⟩, hAt, htr⟩ := h
      have hl' : ms.length = (f.segSrc 𝓢 𝓡𝓐).length + (g.segSrc 𝓢 𝓡𝓐).length := by
        rw [hl]; exact List.length_append
      refine ⟨⟨hs.1, ?_, hWf, hAt.1, fun c hc => htr c (List.mem_append_left _ hc)⟩,
        ⟨hs.2, by rw [List.length_drop]; omega, hWg, hAt.2, fun c hc => htr c (List.mem_append_right _ hc)⟩⟩
      simp only [armIn, List.length_map, List.length_take]
      omega)
    ?_ (𝔩 v.2) recipe 0 0 [] ⟨hside, by rw [hsrc]; rfl, hW, hA, fun _ hc => hc⟩
  intro ρ r offW offV ms _ _ h l s t hr hL hl
  subst hr
  obtain ⟨hs, hlen, -, -, htr⟩ := h
  have hmem : (l, s, t) ∈ recipeTriples recipe := htr _ (List.mem_singleton_self _)
  obtain ⟨hsa, -⟩ := recipeTriples_addresses recipe _ hmem
  -- the source letters are old letters followed by a bank current
  have hsm : ∀ a ∈ sideLetters (routeEx X) 𝒲 (srcPorts 𝓡𝓐 (.coupon l s t)), sm a = false := by
    obtain ⟨e, he⟩ := routeTableSide_entries_respell X hT hprobes typed v hv recipe hrc _ hmem hL
    subst hl
    have hun' := routeSm_transport_source X he
    intro a ha
    have hw : sideLetters (routeEx X) 𝒲 (srcPorts 𝓡𝓐 (.coupon (routeTable X (routeTyping X)).transportLabel s t)) =
        ((respellState p).1.1.word s).map (routeEx X).letterOf := by
      simp only [sideLetters, srcPorts, List.flatMap_cons, List.flatMap_nil, List.append_nil, portWordAt,
        Bool.false_eq_true, ↓reduceIte]
      rw [routeDeco_word X hv hrc hsa]
    rw [hw] at ha
    exact hsmR a (hun' a ha)
  -- the input of the transport is its source
  have hne : ∀ σ ∈ 𝓢 (𝓡𝓐 s), decoWordAt 𝒫 σ.1 σ.2.1 ≠ [] := by
    intro σ hσ
    obtain ⟨u, hu⟩ := hone v hv recipe hrc _ hsa σ hσ
    have := length_decoWordAt_letterNode (P := 𝒫) hu σ.2.1
    intro h0
    rw [h0] at this
    exact absurd this (by simp)
  obtain ⟨hlet, hpos⟩ := transportValue_typedInputReader TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ 𝓈𝓉
    inProgram outP (routeEx X) 𝒲 hun I hin hout rfl 𝓢 hPW (AccTerm.eval leaf fr) ρ l (𝓡𝓐 s) (𝓡𝓐 t) ms hlen hne hs.1
  exact ⟨hsm, hlet, hpos⟩

end Route

end SymPlGH.Record.Direct
