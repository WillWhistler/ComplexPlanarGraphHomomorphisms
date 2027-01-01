module

public import SymPlGH.Paper.Section14PlusC3FrontLen
public import SymPlGH.Paper.Section14PlusKeyFrontVarsOn
public import SymPlGH.Paper.Section14PlusC3LegsOn
public import SymPlGH.Paper.Section14PlusKeyFactsOn
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeysOn

/-!
# The fronts of the keys at their front variables, at a closed text (proof of Lemma 14.36, Rule 3 of the fold)

As `Section14PlusC3FrontKinds`, `Section14PlusC3FrontNums`, `Section14PlusDiscFrontVarsKeys` and
`Section14PlusC3FrontLen`, at a closed text `t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c` whose
expression is the expansion of the term of a disc `Δ`: the front of every key of the list of the fold at its front
numbers `plusFrontVarNumsOn` is read off the labelling of the root at its front variables `plusKeyFrontVars`
(`plusKey_frontVarNumsOn_readAt_keys`), with `plusFrontVarsKindsOn_keys`.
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
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  (((concreteCat X).plusProgram r₀.program)) (c)

/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)

/-- **The kind indices at the front variables are the letters of the front**, at a closed text. -/
theorem plusFrontVarsKindsOn_kindIdx (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (ρ : Equiv.Perm 𝐕) :
    ∀ (ls : List (Fin (𝐔).letters)) (fv : List ℕ), PlusFrontVarsKindsOn X r₀ t ρ ls fv →
      ∀ m (hm : m < ls.length), (Expr.kindIdx t.E).getD (fv.getD m 0) 0 = (ls[m]).succ
  | [], _, _, m, hm => absurd hm (by simp)
  | b :: w, fv, ⟨_, hk, hrest⟩, m, hm => by
      rcases m with _ | m
      · obtain ⟨a, ρ', hki, hx⟩ := kindIdx_of_kindAt_reader (𝐓𝐋𝐔) 1 t.E _ _ hk
        have hab : b = a := plusLifted_lo_letter_eq X hx
        rw [hki, hab]
        rfl
      · have ih := plusFrontVarsKindsOn_kindIdx r₀ t ρ w fv.tail hrest m (by simp at hm; omega)
        have e : fv.getD (m + 1) 0 = fv.tail.getD m 0 := by cases fv <;> simp
        rw [e]
        simpa only [List.getElem_cons_succ] using ih

/-- **The numbers of a front at front variables are read there off the labelling of the root**, at a closed text,
when the readers at the front variables read the letters of the front. -/
theorem plusFrontVarNumsOn_readAt (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) (z : t.Tuple) :
    ∀ (ls : List (Fin (𝐔).letters)) (fv : List ℕ), fv.length = ls.length →
      (∀ m (hm : m < ls.length), (Expr.kindIdx t.E).getD (fv.getD m 0) 0 = (ls[m]).succ) →
      TSelReadAt (valsAt t.E (plusRootLab ws t.hE hid z))
        (frontOfNums ls (plusFrontVarNumsOn X r₀ t hid fv z)) fv
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | b :: w, j :: fv, hl, hk => by
      have ih := plusFrontVarNumsOn_readAt r₀ t hid z w fv (by simpa using hl)
        (fun m hm => by
          have := hk (m + 1) (by simp; omega)
          simpa only [List.getD_cons_succ, List.getElem_cons_succ] using this)
      have e : (fun k => plusFrontVarNumsOn X r₀ t hid (j :: fv) z (k + 1)) = plusFrontVarNumsOn X r₀ t hid fv z := by
        funext k a
        unfold plusFrontVarNumsOn
        simp
      unfold TSelReadAt at ih ⊢
      change (⟨b, plusFrontVarNumsOn X r₀ t hid (j :: fv) z 0 b⟩ ::
        frontOfNums w (fun k => plusFrontVarNumsOn X r₀ t hid (j :: fv) z (k + 1))).map (fun s => s.2.val) = _
      rw [e, List.map_cons, ih, List.map_cons]
      congr 1
      exact plusPresNum_val_on X (hE := t.hE) hid z j b (by
        have := hk 0 (by simp)
        simpa only [List.getD_cons_zero, List.getElem_cons_zero] using this)

set_option maxHeartbeats 4000000 in
/-- **The front of a key at its front variables is read off the labelling of the root**, at a closed text: when the
readers at the front variables `fv` are the letters of the front of the disc of the key at their lifts and there is one
front variable per letter. -/
theorem plusKey_frontVarNumsOn_readAt {r₀ : Record} {c : CExpr (𝐔).signature} {t : ClosedTextOn X (𝐰𝐬 r₀) c}
    {k : PlusDiscKey X} (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid hid k)
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) (hv : k.1.Valid (𝐊 r₀))
    (z : t.Tuple) (ρ : Equiv.Perm 𝐕) (fv : List ℕ)
    (hk : PlusFrontVarsKindsOn X r₀ t ρ ((k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf) fv)
    (hl : fv.length = (k.1.front (𝐊 r₀)).length) :
    TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE hid z))
      (frontOfNums hex.choose.v (plusFrontVarNumsOn X r₀ t hid fv z)) fv := by
  rw [(plusKey_port_front_on X rfl hid h hdk hv _ hex.choose_spec).2]
  exact plusFrontVarNumsOn_readAt X r₀ t hid z _ fv (by rw [hl, List.length_map])
    (plusFrontVarsKindsOn_kindIdx X r₀ t ρ _ fv hk)

set_option maxHeartbeats 4000000 in
/-- **The front variables of every key of the list of the fold have the length of the front of its disc**, at a
closed text: under the hypotheses of `plusFrontVarsKindsOn_keys`. -/
theorem plusKeyFrontVars_length_keys_on (r₀ : Record) {c : CExpr (𝐔).signature} (t : ClosedTextOn X (𝐰𝐬 r₀) c)
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).length = (k.1.front (𝐊 r₀)).length := by
  have hcap : ∀ w, (plusX X (routeTyping X) (concExtra X)).cap w =
      some (readCap (plusLo X (routeTyping X) (concExtra X))
        (letterCapOf (plusLo X (routeTyping X) (concExtra X)) (𝐡𝐝)) w) := fun w =>
    congrArg some (wordCapAt_noRail w)
  have hc := plusCapKinds (concreteCat X) r₀.program (𝐡𝐝) hcap (𝐓𝐋𝐔)
    (fun a => routeLifted_σ_lo_dual (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
      (tablePerm_dual D DL DR C X.fixed X.finite) a) h hv hd hp hR 1
  have hfit : CapFits List.length (plusCapV (concreteCat X) r₀.program (𝐡𝐝) t.E) [] Δ :=
    capFits_of_lens (𝐊 r₀) _ [] Δ hv (fun e he d Lw Y R a hx => (hc e he d Lw Y R a hx).1)
  have hm := (mem_plusDiscList.mp hk).1
  have hl := frontVarsOf_length List.length leaf (plusCapV (concreteCat X) r₀.program (𝐡𝐝) t.E) [] [] Δ hfit
    (by rw [dFrontLen_length (𝐊 r₀), hfront]; rfl)
  obtain ⟨fv, h1, h2⟩ := lookup_of_forall₂ hl (map_fst_frontVarsOf_nil _ _ _ _ Δ)
    (nodup_discPrunedFamily leaf Δ) hm
  unfold plusKeyFrontVars frontVarsAt
  rw [h1, Option.getD_some]
  exact h2.trans (dFrontLen_length (𝐊 r₀) k.1)

set_option maxHeartbeats 4000000 in
/-- **The front of every key of the list of the fold at its front variables is read off the labelling of the root**,
at a closed text (the premise on the fronts in Rule 3 of the fold of Lemma 14.36): under the hypotheses of
`plusFrontVarsKindsOn_keys`. -/
theorem plusKey_frontVarNumsOn_readAt_keys (r₀ : Record) {c : CExpr (𝐔).signature} (t : ClosedTextOn X (𝐰𝐬 r₀) c)
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid hid k)
    (z : t.Tuple) :
    TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE hid z))
      (frontOfNums hex.choose.v (plusFrontVarNumsOn X r₀ t hid (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) z))
      (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) := by
  have hfam := mem_family_of_mem_plusDiscList hk
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  exact plusKey_frontVarNumsOn_readAt X hid hex h (partsDen_at_sub hd hsub) hvk z k.2.2.1 _
    (plusFrontVarsKindsOn_keys X r₀ t rfl h leaf hv hfront hd hp hR hk)
    (plusKeyFrontVars_length_keys_on X r₀ t h leaf hv hfront hd hp hR hk)

end SymPlGH.Paper.Section14Record
