module

public import SymPlGH.Paper.Section14PlusWrapBandSlotsText
public import SymPlGH.Paper.Section14PlusWrapBandLetterSlots
public import SymPlGH.Paper.Section14PlusWrapSlotsAtOn
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedRootOn
public import SymPlGH.Paper.Section14PlusSeamRootFacts
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveAtOn
public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14PlusRootSuppColourOn
public import SymPlGH.Paper.Section14PlusKeyFrontVarsOn
public import SymPlGH.Paper.Section14PlusWrapPosition
public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit
public import SymPlGH.Paper.Section14DiscP2Live
public import SymPlGH.Paper.Section14PlusWrapKeyWiring

/-!
# The slots at the two ends of every letter of a band at a key of a closed disc (Lemma 14.51, proof of Lemma 14.36)

At a closed text `t` whose compressed expression is the flattened term of a valid disc `Δ` with empty front, whose
parts denote values and whose pairings are closings or rotations, with one label per run and every turn letter off the
colour wires linked to a variable: at every key of the list of the fold of `Δ` with a front of old letters whose disc is
a wrap `.wrap [] Xs (.ident Xs) da` by a band of old letters, with the names of the runs of the text and the front
numbers of the keys at their front variables, the slots `PlusBandSlots` of the band hold at the labels of every disc
standing at the position of the key, read with mirrors and its wrapped disc read down at any `Q`
(`plusBandSlots_of_disc`): the slots of Rule 2 along the band in the hypothesis `hw` of `rule2Pieces_union_of_wrap`
at a wrap by a band (`plusWrapValSOn_band_ne_zero_iff`).

The proof reads the disc at the lift of the key (`plusKey_discAt_lift_front_on`), the front kinds and the front
coordinates of the key (`plusFrontKinds_keys_on`, `plusKeyFrontVars_feeds_on`), at each letter the read cup of the
letter standing in the closed expression with the values of its two readers, their kinds and their turn coordinates
(`plusBand_letter_facts`), a chain to the first of them since the leaf of the cup of an old letter is off the colour
wires (`plusChainAt_isSome`), and assembles the slots with `plusBandSlots_at_text_mirror`.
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
open SymPlGH.Paper.WalkTransport
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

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
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The discs of the keys. -/
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
    (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))


set_option maxHeartbeats 16000000 in
/-- **The slots at the two ends of every letter of a band at a key of a closed disc** (Lemma 14.51 at each letter, in
the proof of Lemma 14.36): at a closed text `t` of the flattened term of a valid disc `Δ` with empty front, whose parts
denote values and whose pairings are closings or rotations, with one label per run (`PlusOneStart`) and every turn
letter off the colour wires linked to a variable (`hlink`), at a key of the list of the fold of `Δ` with a front of old
letters whose disc is `.wrap [] Xs (.ident Xs) da` by a band of old letters, with the names of the runs of the text
(`plusHidOn`) and the front numbers `frZ` of the key at its front variables (`hfr`): at a tuple of `Inv`, at every
disc standing at the position of the key, the slots `PlusBandSlots` hold at its labels read with mirrors, its wrapped
disc read down at any `Q`, with the numbers of the left letters and of the right letters read off `frZ`. -/
theorem plusBandSlots_of_disc {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : 𝔻} {leaf : 𝔻 → Bool} {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hpair : PlusPairings (concreteCat X) r₀.program Δ)
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hone : PlusOneStart X ws c)
    (hlink : PlusTurnsLinkedOn X r₀ ws c)
    {da : 𝔻} {Xs : List Letter} (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    (hXs : ∀ a ∈ Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
    (hfr : ∀ z, frZ r₀ t k z =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) z)
    {words : List GroupWordNode} {z : t.Tuple} (hinv : plusInv (le_refl _) (𝐗) ws t.hE words z)
    (Q : ℕ → Bool) :
    ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (𝐗) ws (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
          (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusBandSlots X (routeTyping X) (concExtra X) ((𝐔).toMirrors (dropReads Q ed)) Xs k.2.2.1 (frZ r₀ t k z)
        (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m))) k.2.2.2
        (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _
          (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed Q (lab z)))) := by
  intro vd ed pd lab W o he hD
  subst hws
  subst hc
  have hR : CExpr.expandVars (𝐗) ((concreteCat X).plusProgram r₀.program)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps) := t.hE
  -- the lift of the key and the old front
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X rfl (plusHidOn X r₀ t) h hv hd hR hmem hfold hD
  have hD' := hρ ▸ hD
  have hlines : ∀ x ∈ Xs, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter x))) := fun x hx l =>
    plusLifted_isLine_old X (routeTyping X) (concExtra X) l _
      (hofront _ (List.mem_append_right _ (List.mem_append_right _ (by
        rw [bandRightW_eq_reverse, List.mem_reverse]
        exact List.mem_map_of_mem (f := fun x => 𝐥𝐨 (dualLetter x)) hx))))
  obtain ⟨δ, p, ω⟩ := k
  dsimp only at hk hfr hD hD' hρ hfold hmem ⊢
  subst hk
  -- the position of the key
  have hfam := mem_family_of_mem_plusDiscList hmem
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  have hp : compressedSub (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) p =
      some (plusKeyFlat X r₀ (Disc.wrap [] Xs (.ident Xs) da, p, ω)) := compressedSub_flatten hsub
  -- the front of the wrapped disc
  have hs' : (Δ.term (𝐊 r₀)).sub (p ++ wrapSteps) = some (da.term (𝐊 r₀)) := by
    rw [sub_path hsub]; simp [Disc.term, Term.sub, wrapSteps]
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h (partsDen_at_sub hd hs') hvk.1
  have hvd : vd = (da.front (𝐊 r₀)).map (𝐥𝐨) := congrArg (fun y => y.1.2.1) (Option.some.inj (he.symm.trans h₀))
  -- the front kinds of the key
  have hfk := plusFrontKinds_keys_on X r₀ h leaf hv hfront hd hpair hR hmem
  have hw : ((Disc.wrap [] Xs (.ident Xs) da).front (𝐊 r₀)).map (𝐗).letterOf =
      bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs) := by
    rw [hvd, bandRightW_eq_reverse]
    simp [Disc.front, dualStr_eq, WordNode.dualWord, bandLeftW, List.map_reverse]
    rfl
  have hfk' : FrontKinds (𝐓𝐋𝐔) t.E 1 ω.1
      (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs))
      (plusKeyFrontVars X r₀ t.E leaf Δ p) := hw ▸ hfk
  -- the front coordinates of the key
  have hF := plusKeyFrontVars_feeds_on X r₀ t z h leaf hv hfront hd hpair rfl (mem_plusDiscList.mp hmem).1
  have hl : (concreteCat X).Listed Xs := fun a ha => (hXs a ha).1
  refine plusBandSlots_at_text_mirror X (hE := t.hE) hone hinv rfl hp hl hD' hF hfk' _ _
    (fun i x _ => by rw [hfr z]; rfl) (fun i x _ => by rw [hfr z]; rfl) hlines Q ?_ _
  intro i x hx
  obtain ⟨O, h10, h13, ⟨l₁, hk₁⟩, ⟨l₂, hk₂⟩, m, hm, hm', hu, hu'⟩ :=
    plusBand_letter_facts X t (plusHidOn X r₀ t) rfl (k := (Disc.wrap [] Xs (.ident Xs) da, p, ω)) rfl
      (fun a ha => (hXs a ha).1) hp hD' Q z hx
  -- the leaf of the cup of the letter is off the colour wires
  have hxm : x ∈ (concreteCat X).letters := (hXs x (List.mem_of_getElem? hx)).1
  have hxo : x.1 ∈ (concreteCat X).oldNames := hold x (List.mem_of_getElem? hx)
  obtain ⟨νx, p', O', r', ⟨-, hcx, hBx⟩, -⟩ :=
    plusBandCupsAt_letter X Xs _ _ _ _ _ (plusBandCupsAt_key X t (plusHidOn X r₀ t)
      (k := (Disc.wrap [] Xs (.ident Xs) da, p, ω)) rfl hp hD') i x hx
  have hnc : ¬ ColourTurnC (concreteCat X) r₀.program (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
      (compressedBase (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) p 0 + 1 + 2 * i, 0) := by
    have hsa : SitsAt (concreteCat X) r₀.program (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
        (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) 0 := subAt_self _
    have hle := (hsa.of_compressedSub hcx).2.1 _ (List.mem_singleton_self _)
    erw [hBx] at hle
    dsimp only at hle
    have hport : portWordAt ((concreteCat X).plusProgram r₀.program)
        ((concreteCat X).leafAddr r₀.program x, false) = [x] := by
      simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r₀.program x hxm]
    intro hcol
    unfold ColourTurnC at hcol
    erw [colAt_of_mem (leaves_nodup _) hle 0] at hcol
    simp only [leafLetterF, hport] at hcol
    have hc0 := plus_colF_old X hxm hxo
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hcol
    exact Bool.false_ne_true (hc0.symm.trans hcol)
  exact ⟨m, O + 10, O + 13, l₁, l₂, hm, hm', hu, hu', hk₁, hk₂, plusTurn_chainAt_isSome X hlink hu hnc,
    h10, h13⟩

end SymPlGH.Paper.Section14Record
