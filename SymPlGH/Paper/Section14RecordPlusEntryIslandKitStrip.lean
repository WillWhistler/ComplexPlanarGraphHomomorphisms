module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitStripValues
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTree
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitReads
public import SymPlGH.Paper.Section14RecordPlusValueTrees
public import SymPlGH.Paper.Section14RecordKitDetachedReadsKit
public import SymPlGH.Paper.Section14RecordPlusCloseNodes

/-!
# The strip step of the island comparison at the kit (Lemma 14.37, Section 14.10)

At the kit a crossing node of the tree of a detached tree, the cup of the string `Y` of a node beside the colour wire
and the crossing of the colour wire with `Y` from its left, expands with no variables to the passage of the strand
through `Y` (`kit_strip_cross`). With the enlarged strip of the island table on `Y`, whose entries are the passages
through `Y` and `Yᵛ` around the strip coupon of the chain, and the plainness of the two passages as crossings of
`D⁺`, every crossing node matches the enlarged strip on its word when the subtrees match (`kit_treeMatch_strip`):
the strip step of the tree relation at the kit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Section14RecordKit
open scoped BigOperators

section Generic

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜} {aV a : Fin n}

theorem crossWord_ports_append (W : ℕ → Word) (l₁ l₂ : List (ℕ × Bool)) :
    SymPlGH.Record.Direct.crossWord W (l₁ ++ l₂) =
      SymPlGH.Record.Direct.crossWord W l₁ ++ SymPlGH.Record.Direct.crossWord W l₂ := by
  simp [SymPlGH.Record.Direct.crossWord, List.flatMap_append]

theorem expandsTo_cast {X : CompressedExpansion S} {ws : WordProgram} {c : CExpr S} {u v u' v' : List (Fin n)}
    {F : List ℕ → List ℕ → 𝕜} (h : ExpandsTo dim mat X ws c u v F) (hu : u = u') (hv : v = v') :
    ExpandsTo dim mat X ws c u' v' F := by
  subst hu hv
  exact h

/-- **The enlarged strip on indices with the passages as blocks** (the form `hsl` of the strip step): the passages
through `Y` and `Yᵛ` are the passage blocks of the words, when the letters name them back. -/
theorem stripValue_of_passage {N : ℕ} (g : Blocks 𝕜) (hiL : Fin n → Letter) (lo : Letter → Fin n) {Yw Ydw : Word}
    (hU : (Yw.map lo).map hiL = Yw) (hUd : (Ydw.map lo).map hiL = Ydw)
    (E : OExpr S [aV, aV, a] (Yw.map lo ++ ([aV, aV, a] ++ Ydw.map lo))) {F : List ℕ → List ℕ → 𝕜}
    (hE : ExpValue dim mat E F) (St : ℕ → List ℕ → ℕ → List ℕ → 𝕜)
    (hlaw : ∀ (yo : WordIdx dim (Yw.map lo)) (yo' : WordIdx dim (Ydw.map lo)) (m z : WordIdx dim [aV, aV, a]),
      F (idxList dim (Yw.map lo) yo ++ (idxList dim [aV, aV, a] m ++ idxList dim (Ydw.map lo) yo'))
          (idxList dim [aV, aV, a] z) =
        ∑ yi : WordIdx dim (Yw.map lo), ∑ yi' : WordIdx dim (Ydw.map lo),
          wordBlock N g Yw (railLegV aV a m).1.val (railLegV aV a z).1.val (idxList dim (Yw.map lo) yo)
              (idxList dim (Yw.map lo) yi) *
            St (railLegC aV a z).1.val (idxList dim (Yw.map lo) yi) (railLegC aV a m).1.val
              (idxList dim (Ydw.map lo) yi') *
            wordBlock N g Ydw (railLegA aV a z).1.val (railLegA aV a m).1.val (idxList dim (Ydw.map lo) yo')
              (idxList dim (Ydw.map lo) yi')) :
    ∀ m z, Expr.value dim mat E m z = ∑ yi, ∑ yi',
      (fun (yo : WordIdx dim (Yw.map lo)) (x zz : WordIdx dim [aV]) (yi : WordIdx dim (Yw.map lo)) =>
          railPassBlock dim N g hiL (Yw.map lo) yo x zz yi)
          (triL (Yw.map lo) [aV, aV, a] (Ydw.map lo) m) (railLegV aV a (triM (Yw.map lo) [aV, aV, a] (Ydw.map lo) m))
          (railLegV aV a z) yi *
        (fun (zC : WordIdx dim [aV]) (yi : WordIdx dim (Yw.map lo)) (c' : WordIdx dim [aV])
            (yi' : WordIdx dim (Ydw.map lo)) =>
          St zC.1.val (idxList dim (Yw.map lo) yi) c'.1.val (idxList dim (Ydw.map lo) yi'))
          (railLegC aV a z) yi (railLegC aV a (triM (Yw.map lo) [aV, aV, a] (Ydw.map lo) m)) yi' *
        (fun (xA : WordIdx dim [a]) (yo yi : WordIdx dim (Ydw.map lo)) (x : WordIdx dim [a]) =>
          railPassBlock dim N g hiL (Ydw.map lo) yo x xA yi)
          (railLegA aV a (triM (Yw.map lo) [aV, aV, a] (Ydw.map lo) m)) (triR (Yw.map lo) [aV, aV, a] (Ydw.map lo) m)
          yi' (railLegA aV a z) := by
  intro m z
  rw [hE, idxList_append, idxList_append, hlaw]
  simp only [railPassBlock, hU, hUd]

end Generic

section KitBV

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐂" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐐" => plusDataKit X B V
set_option hygiene false in
local notation "𝐋" => routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐀𝐕" => 𝐐.X.letterOf ((𝐂).colourLetter s true)
set_option hygiene false in
local notation "𝐀𝐚" => 𝐐.X.letterOf ((𝐂).colourLetter s false)
set_option hygiene false in
local notation "𝐘" => portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b)
set_option hygiene false in
local notation "𝐘𝐝" => portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, !b)

/-- **The words of the program of a record have old names at the kit.** -/
theorem kit_oldWords (ws : WordProgram) : (𝐂).OldWords ws := fun _ _ a ha => by
  obtain ⟨x, -, hax⟩ := List.mem_flatMap.mp ha
  exact (pieceHyps_kit X B V ws).old x a hax

/-- **The word of a node of the program is a word of old letters at the kit.** -/
theorem kit_node_old (ws : WordProgram) {p : ℕ} (hp : p < ws.length) (b : Bool) :
    ∀ a ∈ 𝐘, a.1 ∈ (𝕋).oldLetters := fun a ha => by
  have := (PlusCatalogue.portOK_flatAddr (kit_oldWords X B V ws) p hp b).2 a ha
  rwa [plusCatalogue_oldNames_eq] at this

set_option maxHeartbeats 1600000 in
/-- **A crossing node at the kit expands to the passage of the strand through its word**: the cup of the string `Y`
of a node beside the colour wire, then the crossing of the colour wire with `Y` from its left beside `Yᵛ`, read at
`(yi, c'', yi')` and the colour `c₀` of the root, is the block `h^Y_(c'' c₀)(yi, yi'.reverse)`. -/
theorem kit_strip_cross (s : Bool) (ws : WordProgram) {p : ℕ} (hp : p < ws.length) (b : Bool) :
    ∃ (W₁ : List (Fin 𝐐.R.letters)) (E₁ : OExpr 𝐐.R.signature [𝐀𝐚] W₁)
      (E₂ : OExpr 𝐐.R.signature W₁ (𝐘.map 𝐐.X.letterOf ++ ([𝐀𝐚] ++ (WordNode.dualWord 𝐘).map 𝐐.X.letterOf))),
      CExpr.expandVars 𝐐.X ((𝐂).plusProgram ws)
          (.tensor (.identity ((𝐂).colourPort ws s false)) (.cup ((𝐂).flatAddr ws p, b))) =
        some (⟨[𝐀𝐚], W₁, E₁⟩, []) ∧
      CExpr.expandVars 𝐐.X ((𝐂).plusProgram ws)
          (.tensor ((𝐂).crossRight ws s false [((𝐂).flatAddr ws p, b)]) (.identity ((𝐂).flatAddr ws p, !b))) =
        some (⟨W₁, _, E₂⟩, []) ∧
      ∀ yi c'' yi' c₀, Expr.value 𝐐.R.letterDim (plusRD X (routeTyping X) 𝐱).signatureMat (Expr.comp E₁ E₂)
          (triMk (𝐘.map 𝐐.X.letterOf) [𝐀𝐚] ((WordNode.dualWord 𝐘).map 𝐐.X.letterOf) yi c'' yi') c₀ =
        wordBlock (𝕋).q ((𝕋).pass s) 𝐘 c''.1.val c₀.1.val (idxList 𝐐.R.letterDim (𝐘.map 𝐐.X.letterOf) yi)
          (idxList 𝐐.R.letterDim ((WordNode.dualWord 𝐘).map 𝐐.X.letterOf) yi').reverse := by
  have h := pieceHyps_kit X B V ws
  have okProgram := PlusCatalogue.portOK_flatAddr (kit_oldWords X B V ws) p hp b
  have hold := kit_node_old X B V ws hp b
  have hYd : WordNode.dualWord 𝐘 = 𝐘𝐝 := (portWordAt_flip _ _).symm
  have lY : (𝐂).Listed 𝐘 := h.port _
  have lYd : (𝐂).Listed (WordNode.dualWord 𝐘) := PlusCatalogue.listed_dual.mpr lY
  have lA : (𝐂).Listed [(𝐂).colourLetter s false] := by simp
  have iA := cden_identity (P := 𝐐) (pw := (𝐂).plusProgram ws) ((𝐂).colourPort ws s false)
  rw [word_colourPort] at iA
  have uY := cden_cup (pw := (𝐂).plusProgram ws) h.turns ((𝐂).flatAddr ws p, b) (h.dfits (h.port _))
  have cr := cden_crossRight h s [((𝐂).flatAddr ws p, b)] (by simpa using okProgram)
  simp only [List.map_cons, List.map_nil] at cr
  have iYd := cden_identity (P := 𝐐) (pw := (𝐂).plusProgram ws) ((𝐂).flatAddr ws p, !b)
  rw [← hYd] at iYd
  have c1 := cden_tensor iA uY
  have c2 := cden_tensor cr iYd
  have hmid : (NVal.tensor (NVal.idOn [(𝐂).colourLetter s false]) (NVal.cupOf 𝐘)).tgt =
      (NVal.tensor ((𝐂).crossRightV (𝕋).alphabet.dim s false [𝐘]) (NVal.idOn (WordNode.dualWord 𝐘))).src := by
    simp [NVal.tensor, NVal.idOn, NVal.cupOf, crossRightV_src]
  have c12 := cden_comp (dimE := (𝕋).alphabet.dim) c1 c2 hmid
    (h.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, lY]))
  have hsrc : (NVal.tensor (NVal.idOn [(𝐂).colourLetter s false]) (NVal.cupOf 𝐘)).src.map 𝐐.X.letterOf = [𝐀𝐚] := by
    simp [NVal.tensor, NVal.idOn, NVal.cupOf]
  have htgt : (NVal.tensor ((𝐂).crossRightV (𝕋).alphabet.dim s false [𝐘]) (NVal.idOn (WordNode.dualWord 𝐘))).tgt.map 𝐐.X.letterOf =
      𝐘.map 𝐐.X.letterOf ++ ([𝐀𝐚] ++ (WordNode.dualWord 𝐘).map 𝐐.X.letterOf) := by
    simp [NVal.tensor, NVal.idOn, crossRightV_tgt]
  have d1 := Denotes.cast c1 hsrc rfl
  have d2 := Denotes.cast c2 (congrArg (List.map 𝐐.X.letterOf) hmid.symm) htgt
  have d12 := Denotes.cast c12 hsrc htgt
  obtain ⟨E₁, ps₁, he₁, -⟩ := d1
  obtain ⟨E₂, ps₂, he₂, -⟩ := d2
  obtain ⟨E₁₂, ps₁₂, he₁₂, hm₁₂⟩ := d12
  obtain rfl := expandVars_noVars 𝐐.X ((𝐂).plusProgram ws) _ (by simp [cexprNoVars]) he₁
  obtain rfl := expandVars_noVars 𝐐.X ((𝐂).plusProgram ws) _
    (by simp [cexprNoVars, cexprNoVars_crossRight]) he₂
  refine ⟨_, E₁, E₂, he₁, he₂, fun yi c'' yi' c₀ => ?_⟩
  rw [expandVars_comp_eq he₁ he₂] at he₁₂
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at he₁₂
  obtain ⟨rfl, -⟩ := he₁₂
  apply (routeLetters X).K.complexEmbedding.injective
  have hv := hm₁₂ (triMk _ [𝐀𝐚] _ yi c'' yi') c₀
  rw [value_matC] at hv
  refine hv.trans ?_
  rw [idxList_tri_symm, idxList_single, idxList_single]
  -- the values on the valid index lists
  have vyi : Valid (𝕋).alphabet.dim 𝐘 (idxList 𝐐.R.letterDim (𝐘.map 𝐐.X.letterOf) yi) := valid_idxList _ (h.dfits lY) yi
  have vyi' : Valid (𝕋).alphabet.dim (WordNode.dualWord 𝐘) (idxList 𝐐.R.letterDim ((WordNode.dualWord 𝐘).map 𝐐.X.letterOf) yi') :=
    valid_idxList _ (h.dfits lYd) yi'
  have vc : Valid (𝕋).alphabet.dim [(𝐂).colourLetter s false] [c''.1.val] := valid_idxList _ (h.dfits lA) c''
  have hq : 𝐐.R.letterDim 𝐀𝐚 = (𝕋).q := kit_dim_colour X B V s false
  have hc₀ : c₀.1.val < (𝕋).q := hq ▸ c₀.1.isLt
  have hc'' : c''.1.val < (𝕋).q := hq ▸ c''.1.isLt
  have vc₀ : Valid (𝕋).alphabet.dim [(𝐂).colourLetter s false] [c₀.1.val] := valid_idxList _ (h.dfits lA) c₀
  -- the composite against the crossing node with the identity between the halves of the cup
  have hT : NVal.EqOn (𝕋).alphabet.dim (NVal.tensor (NVal.idOn 𝐘) (NVal.tensor (NVal.idOn [(𝐂).colourLetter s false])
      (NVal.idOn (WordNode.dualWord 𝐘)))) (NVal.idOn (𝐘 ++ ([(𝐂).colourLetter s false] ++ (WordNode.dualWord 𝐘)))) :=
    (NVal.EqOn.tensor (NVal.EqOn.refl _) (tensor_idOn_eqOn _ _)).trans (tensor_idOn_eqOn _ _)
  have e2 := (NVal.EqOn.comp (NVal.EqOn.refl ((NVal.tensor ((𝐂).crossRightV (𝕋).alphabet.dim s false [𝐘])
      (NVal.idOn (WordNode.dualWord 𝐘))))) hT (by simp [NVal.tensor, NVal.idOn, crossRightV_tgt])).trans
    (comp_idOn_right' _ (by simp [NVal.tensor, NVal.idOn, crossRightV_tgt]))
  have e4 := NVal.EqOn.comp (NVal.EqOn.refl _) e2 hmid
  have vo : Valid (𝕋).alphabet.dim (𝐘 ++ ([(𝐂).colourLetter s false] ++ (WordNode.dualWord 𝐘)))
      (idxList 𝐐.R.letterDim (𝐘.map 𝐐.X.letterOf) yi ++ ([c''.1.val] ++ idxList 𝐐.R.letterDim ((WordNode.dualWord 𝐘).map 𝐐.X.letterOf) yi')) :=
    SymPlGH.Record.Direct.valid_append_iff.mpr ⟨_, _, rfl, vyi, SymPlGH.Record.Direct.valid_append_iff.mpr ⟨_, _, rfl, vc, vyi'⟩⟩
  rw [← e4.2.2 _ _ (by simpa [NVal.comp, NVal.tensor, NVal.idOn, crossRightV_tgt] using vo)
    (by simpa [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf] using vc₀)]
  refine (crossShape_f X B V s hold rfl (NVal.idOn [kitColour X s]) rfl vyi vc vyi' hc₀).trans ?_
  rw [Finset.sum_eq_single ⟨c''.1.val, hc''⟩ (fun v _ hv => by
    have : ¬ [c''.1.val] = [v.val] := fun e => hv (Fin.ext (List.cons.inj e).1.symm)
    simp [NVal.idOn, this]) (by simp)]
  simp [NVal.idOn]

/-- **The entries of the enlarged strip of a side at the kit**, on the index lists of the datum: the passage of the
strand through `Y` between the colours of the legs `Aᵛ`, the strip coupon of the chain at the colours of the legs of
the chain, and the passage through `Yᵛ` between the colours of the legs `A`. -/
theorem kit_strip_law (s : Bool) (Yw : Word) (hold : ∀ a ∈ Yw, a.1 ∈ (𝕋).oldLetters) :
    ∀ (yo : WordIdx 𝐐.R.letterDim (Yw.map 𝐐.X.letterOf))
      (yo' : WordIdx 𝐐.R.letterDim ((WordNode.dualWord Yw).map 𝐐.X.letterOf))
      (m z : WordIdx 𝐐.R.letterDim [𝐀𝐕, 𝐀𝐕, 𝐀𝐚]),
      (𝕋).alphabet.coupon ((𝕋).islandLabel (.sl ((𝕋).L.strand s) Yw)) (enlargedLegWord ((𝕋).L.strand s))
          (Yw ++ (enlargedLegWord ((𝕋).L.strand s) ++ WordNode.dualWord Yw))
          (idxList 𝐐.R.letterDim (Yw.map 𝐐.X.letterOf) yo ++ (idxList 𝐐.R.letterDim [𝐀𝐕, 𝐀𝐕, 𝐀𝐚] m ++
            idxList 𝐐.R.letterDim ((WordNode.dualWord Yw).map 𝐐.X.letterOf) yo'))
          (idxList 𝐐.R.letterDim [𝐀𝐕, 𝐀𝐕, 𝐀𝐚] z) =
        ∑ yi : WordIdx 𝐐.R.letterDim (Yw.map 𝐐.X.letterOf),
          ∑ yi' : WordIdx 𝐐.R.letterDim ((WordNode.dualWord Yw).map 𝐐.X.letterOf),
          wordBlock (𝕋).q ((𝕋).pass s) Yw (railLegV 𝐀𝐕 𝐀𝐚 m).1.val (railLegV 𝐀𝐕 𝐀𝐚 z).1.val
              (idxList 𝐐.R.letterDim (Yw.map 𝐐.X.letterOf) yo) (idxList 𝐐.R.letterDim (Yw.map 𝐐.X.letterOf) yi) *
            (𝕋).alphabet.coupon ((𝕋).strip s) []
              ([((𝕋).L.strand s, false)] ++ (Yw ++ ([((𝕋).L.strand s, true)] ++ WordNode.dualWord Yw)))
              ([(railLegC 𝐀𝐕 𝐀𝐚 z).1.val] ++ (idxList 𝐐.R.letterDim (Yw.map 𝐐.X.letterOf) yi ++
                ([(railLegC 𝐀𝐕 𝐀𝐚 m).1.val] ++
                  idxList 𝐐.R.letterDim ((WordNode.dualWord Yw).map 𝐐.X.letterOf) yi'))) [] *
            wordBlock (𝕋).q ((𝕋).pass s) (WordNode.dualWord Yw) (railLegA 𝐀𝐕 𝐀𝐚 z).1.val (railLegA 𝐀𝐕 𝐀𝐚 m).1.val
              (idxList 𝐐.R.letterDim ((WordNode.dualWord Yw).map 𝐐.X.letterOf) yo')
              (idxList 𝐐.R.letterDim ((WordNode.dualWord Yw).map 𝐐.X.letterOf) yi') := by
  intro yo yo' m z
  have holdd := kitOld_dualWord X hold
  have fY : DFits (𝕋).alphabet.dim 𝐐 Yw := fun a ha =>
    (pieceHyps_kit X B V []).fits a (plusCatalogue_letters_mem X B V (hold a ha))
  have fYd : DFits (𝕋).alphabet.dim 𝐐 (WordNode.dualWord Yw) := fun a ha =>
    (pieceHyps_kit X B V []).fits a (plusCatalogue_letters_mem X B V (holdd a ha))
  have hV : (𝐋).dim 𝐀𝐕 = (𝕋).q := kit_dim_colour X B V s true
  have hA : (𝐋).dim 𝐀𝐚 = (𝕋).q := kit_dim_colour X B V s false
  rw [idxList_enlarged m, idxList_enlarged z]
  rw [(𝕋).enlargedStripLaw s Yw _ _ _ _ _ _ _ _ ((railLegV 𝐀𝐕 𝐀𝐚 z).1.isLt.trans_eq hV)
    ((railLegC 𝐀𝐕 𝐀𝐚 z).1.isLt.trans_eq hV) ((railLegA 𝐀𝐕 𝐀𝐚 z).1.isLt.trans_eq hA)
    ((railLegV 𝐀𝐕 𝐀𝐚 m).1.isLt.trans_eq hV) ((railLegC 𝐀𝐕 𝐀𝐚 m).1.isLt.trans_eq hV)
    ((railLegA 𝐀𝐕 𝐀𝐚 m).1.isLt.trans_eq hA) (valid_idxList _ fY yo) (valid_idxList _ fYd yo')]
  rw [← sum_idxList Yw fY]
  simp_rw [← sum_idxList (WordNode.dualWord Yw) fYd]

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐀" => (plusTDatum X (routeTyping X) (kitExtra X B V)).regAlgebra
  (plusTD_laws X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐏" => (routeLifted (plusTD X (routeTyping X) (kitExtra X B V))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).passage
  (plusTD_laws X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐌" => routeMat (plusCore X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜
set_option hygiene false in
local notation "𝚷" => twistedResolution (plusTDatum X (routeTyping X) (kitExtra X B V))
  (plusTwist X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐑𝐬" => railFn (𝐋).dim (𝕋).q ((𝕋).pass s) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
  (𝐐.X.letterOf ((𝐂).colourLetter s true)) (𝐐.X.letterOf ((𝐂).colourLetter s false))
set_option hygiene false in
local notation "𝐡" => RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X))

variable (Θ : Equiv.Perm (ClassVariant D DL DR C) → ∀ a, Fin (𝐐.readers a) →
    Matrix ((plusTDatum X (routeTyping X) 𝐱).Reg × WordIdx (𝐋).dim [a])
      ((plusTDatum X (routeTyping X) 𝐱).Reg × WordIdx (𝐋).dim [a]) (routeLetters X).K.K)

set_option maxHeartbeats 4000000 in
/-- **The strip step of the island comparison at the kit**: every crossing node of the tree of a detached
tree, the crossing of the colour wire with the string `Y` of a node after the cup of `Y`, matches the enlarged strip on
the word of the node at its written words when the subtrees match; the hypothesis `hstrip` of the tree induction
(`rel_treeMap`, `treeMatch_treeMap`) at the kit. -/
theorem kit_treeMatch_strip (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (s : Bool) (ws ws' : WordProgram)
    (tbl : ℕ → (u v : Word) → Option (OExpr 𝐐.R.signature (u.map 𝐐.X.letterOf) (v.map 𝐐.X.letterOf)))
    (htbl : ∀ Y : Word, (∀ y ∈ Y, y.1 ∈ (𝕋).oldLetters) →
      tbl ((kitEvalData X B V).labSl s) (enlargedLegWord ((𝕋).L.strand s))
          (Y ++ (enlargedLegWord ((𝕋).L.strand s) ++ WordNode.dualWord Y)) =
        kitIslandTable X B V ((kitEvalData X B V).labSl s) (enlargedLegWord ((𝕋).L.strand s))
          (Y ++ (enlargedLegWord ((𝕋).L.strand s) ++ WordNode.dualWord Y)))
    (cp : Expr 𝐐.R.signature [𝐀𝐕] [𝐀𝐚])
    (hcp : ∀ o i, Expr.value (𝐋).dim 𝐌 cp o i = if o.1.val = i.1.val then 1 else 0)
    (I : IslandPorts 𝐐.R.signature) (W : ℕ → Word) (leafP : Letter → ℕ × Bool) (Zw word : ℕ → Word)
    (hlab : ∀ Y, I.labSl Y = (kitEvalData X B V).labSl s)
    (hleg : portWordAt ws' I.leg = enlargedLegWord ((𝕋).L.strand s))
    (hleafP : ∀ a, leafP a = ((𝐂).leafAddr ws a, false))
    (hW : ∀ j < ((𝐂).plusProgram ws).length, W j = ((𝐂).plusProgram ws).word j) :
    ∀ (p : ℕ) (b : Bool) (c : GPTree) (kk : ℕ) (cj e : CExpr 𝐐.R.signature), p < ws.length →
      IslandPlaced I ws' W leafP ((𝐂).colourLetter s false) Zw kk (.strip ((𝐂).nodePort ws p b) c) →
      TreeMatch 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := tbl }
        ((𝐂).plusProgram ws) ws' (kitForced X B V) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)) 𝐀𝐕 𝐀𝐚 𝐑𝐬 cp
        cj e →
      TreeMatch 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := tbl }
        ((𝐂).plusProgram ws) ws' (kitForced X B V) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)) 𝐀𝐕 𝐀𝐚 𝐑𝐬 cp
        ((𝐂).crossNodeC ws s ((𝐂).flatAddr ws p, b) ((𝐂).flatAddr ws p, !b) cj)
        (stripNodeC I (SymPlGH.Record.Direct.portWord word ((𝐂).nodePort ws p b)) kk e) := by
  intro p b c kk cj e hp hpl hA
  have hnp : (𝐂).nodePort ws p b = ((𝐂).flatAddr ws p, b) := by
    unfold PlusCatalogue.nodePort; rw [if_pos hp]
  rw [hnp] at hpl
  obtain ⟨-, hw0, hw1, hw2⟩ := islandPlaced_strip hpl
  have hlt : (𝐂).flatAddr ws p < ((𝐂).plusProgram ws).length := by
    have := (𝐂).nodePort_lt ws p b; rwa [hnp] at this
  have hold := kit_node_old X B V ws hp b
  -- the written words
  have hWp : ∀ b', SymPlGH.Record.Direct.crossWord W [((𝐂).flatAddr ws p, b')] =
      portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b') := by
    intro b'
    simp only [SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      SymPlGH.Record.Direct.portWord, portWordAt, hW _ hlt]
  have hAbar : (((𝐂).colourLetter s false).1, !((𝐂).colourLetter s false).2) = (𝐂).colourLetter s true := by
    rw [kitCatalogue_colourLetter, kitCatalogue_colourLetter]; rfl
  have hleafW : ∀ c' : Bool, W ((𝐂).leafAddr ws ((𝐂).colourLetter s c')) = [(𝐂).colourLetter s c'] := fun c' => by
    rw [hW _ (leafAddr_lt_plusProgram (𝐂) ws _), (𝐂).word_leafAddr ws _ ((𝐂).colourLetter_mem s c')]
  have hlegs : SymPlGH.Record.Direct.crossWord W (legPorts leafP ((𝐂).colourLetter s false)) =
      enlargedLegWord ((𝕋).L.strand s) := by
    simp only [legPorts, SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hleafP, hAbar, SymPlGH.Record.Direct.portWord, Bool.false_eq_true, ↓reduceIte, hleafW]
    rw [kitCatalogue_colourLetter, kitCatalogue_colourLetter]
    rfl
  have hqY : portWordAt ws' (I.wp kk) = portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b) := hw0.trans (hWp b)
  have hqYd : portWordAt ws' (I.wp (kk + 1)) =
      WordNode.dualWord (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b)) :=
    hw1.trans ((hWp (!b)).trans (portWordAt_flip _ ((𝐂).flatAddr ws p, b)))
  have hql : portWordAt ws' (I.wp (kk + 2)) = portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b) ++
      (enlargedLegWord ((𝕋).L.strand s) ++
        WordNode.dualWord (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b))) := by
    rw [hw2, crossWord_ports_append, crossWord_ports_append, hlegs]
    simp only [hWp]
    rw [portWordAt_flip _ ((𝐂).flatAddr ws p, b)]
  -- the enlarged strip
  have hu : (enlargedLegWord ((𝕋).L.strand s)).map (plusLo X (routeTyping X) 𝐱) = [𝐀𝐕, 𝐀𝐕, 𝐀𝐚] := by
    rw [kitCatalogue_colourLetter, kitCatalogue_colourLetter]; rfl
  obtain ⟨Esl, hEsl, hval⟩ := expandsTo_cast (kitIsland_expandsTo_sl X B V tbl s _ hold hleg hql (htbl _ hold)) hu
    (v' := (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b)).map 𝐐.X.letterOf ++ ([𝐀𝐕, 𝐀𝐕, 𝐀𝐚] ++
      (WordNode.dualWord (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b))).map 𝐐.X.letterOf))
    (by rw [List.map_append, List.map_append]; exact congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) hu rfl))
  rw [← hlab (SymPlGH.Record.Direct.portWord word ((𝐂).nodePort ws p b))] at hEsl
  have hsl := stripValue_of_passage (N := (𝕋).q) ((𝕋).pass s) 𝐡 𝐐.X.letterOf (kit_map_name X B V hold)
    (kit_map_name X B V (kitOld_dualWord X hold)) Esl hval
    (fun (c : ℕ) (yi : List ℕ) (c' : ℕ) (yi' : List ℕ) => (𝕋).alphabet.coupon ((𝕋).strip s) []
      ([((𝕋).L.strand s, false)] ++ (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b) ++
        ([((𝕋).L.strand s, true)] ++ WordNode.dualWord (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b)))))
      ([c] ++ (yi ++ ([c'] ++ yi'))) []) (kit_strip_law X B V s _ hold)
  -- the crossing node
  obtain ⟨W₁, E₁, E₂, hX₁, hX₂, hV₁₂⟩ := kit_strip_cross X B V s ws hp b
  have hV : (𝐋).dim 𝐀𝐕 = (𝕋).q := kit_dim_colour X B V s true
  have hA2 : (𝐋).dim 𝐀𝐚 = (𝕋).q := kit_dim_colour X B V s false
  have h := pieceHyps_kit X B V ws
  have lY : (𝐂).Listed (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b)) := h.port _
  have hstrip := stripCopy_of_values (hA2.trans hV.symm) cp hcp (Expr.comp E₁ E₂)
    (fun (c : ℕ) (yi : List ℕ) (c' : ℕ) (yi' : List ℕ) => (𝕋).alphabet.coupon ((𝕋).strip s) []
      ([((𝕋).L.strand s, false)] ++ (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b) ++
        ([((𝕋).L.strand s, true)] ++ WordNode.dualWord (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b)))))
      ([c] ++ (yi ++ ([c'] ++ yi'))) []) (fun yi c'' yi' c₀ => by
    refine (hV₁₂ yi c'' yi' c₀).trans ?_
    exact ((𝕋).strip_coupon_block (s := s) _ _ _ _ _ (valid_idxList _ (h.dfits lY) yi)
      (valid_idxList _ (h.dfits (PlusCatalogue.listed_dual.mpr lY)) yi')).symm)
  -- the squares
  have hσv : (𝐋).σ 𝐀𝐕 = 1 := by
    rw [kitCatalogue_colourLetter]; exact kit_sigma_colour X (routeTyping X) 𝐱 s true
  have hσa : (𝐋).σ 𝐀𝐚 = 1 := by
    rw [kitCatalogue_colourLetter]; exact kit_sigma_colour X (routeTyping X) 𝐱 s false
  obtain ⟨EL, hELp, hELv⟩ := kit_strip_crossL X B V s _ hold
  obtain ⟨ER, hERp, hERv⟩ := kit_strip_crossR X B V s _ (kitOld_dualWord X hold)
  have hDl := plainAt_squareL hσv EL hELp _ hELv
  have hDr := plainAt_squareR hσa ER hERp
    (fun xA yo yi x => railPassBlock (𝐋).dim (𝕋).q ((𝕋).pass s) 𝐡
      ((WordNode.dualWord (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b))).map 𝐐.X.letterOf) yo x xA yi)
    hERv
  have hJ := fun Uc o Xx => railFn_strip (g := (𝕋).pass s) (hiL := 𝐡) hV hA2
    ((portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b)).map 𝐐.X.letterOf)
    ((WordNode.dualWord (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b))).map 𝐐.X.letterOf) Uc o Xx
  have hWX : wrapUnits (.comp (.tensor (.identity ((𝐂).colourPort ws s false)) (.cup ((𝐂).flatAddr ws p, b)))
      (.comp (.tensor ((𝐂).crossRight ws s false [((𝐂).flatAddr ws p, b)]) (.identity ((𝐂).flatAddr ws p, !b)))
        (.tensor (.identity ((𝐂).flatAddr ws p, b)) (.tensor cj (.identity ((𝐂).flatAddr ws p, !b)))))) =
      wrapUnits cj := by
    simp [wrapUnits, wrapUnits_of_cexprNoVars ((𝐂).crossRight ws s false [((𝐂).flatAddr ws p, b)])
      (cexprNoVars_crossRight (𝐂) ws s false _)]
  intro u v E ps hE
  exact treeMatch_strip (mat := 𝐌)
    (fun t => twistedResolution_complete (plusTD_laws X (routeTyping X) 𝐱) (plusTwist_laws X (routeTyping X) 𝐱) t)
    readers_complete hσv hσa ((𝐂).flatAddr ws p, b) ((𝐂).flatAddr ws p, !b) (I.wp kk) (I.wp (kk + 1)) rfl
    (by rw [portWordAt_flip _ ((𝐂).flatAddr ws p, b)] <;> rfl) (by rw [hqY] <;> rfl) (by rw [hqYd] <;> rfl) E₁ E₂ hX₁ hX₂ _ I.leg
    (I.wp (kk + 2)) Esl hEsl hWX
    (fun yo x zz yi => railPassBlock (𝐋).dim (𝕋).q ((𝕋).pass s) 𝐡 ((portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b)).map 𝐐.X.letterOf) yo x zz yi)
    (fun xA yo yi x => railPassBlock (𝐋).dim (𝕋).q ((𝕋).pass s) 𝐡
      ((WordNode.dualWord (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b))).map 𝐐.X.letterOf) yo x xA yi)
    (fun zC yi c' yi' => (fun (c : ℕ) (yi : List ℕ) (c' : ℕ) (yi' : List ℕ) => (𝕋).alphabet.coupon ((𝕋).strip s) []
      ([((𝕋).L.strand s, false)] ++ (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b) ++
        ([((𝕋).L.strand s, true)] ++ WordNode.dualWord (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b)))))
      ([c] ++ (yi ++ ([c'] ++ yi'))) []) zC.1.val (idxList (𝐋).dim ((portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b)).map 𝐐.X.letterOf) yi) c'.1.val
      (idxList (𝐋).dim ((WordNode.dualWord (portWordAt ((𝐂).plusProgram ws) ((𝐂).flatAddr ws p, b))).map 𝐐.X.letterOf) yi'))
    hsl hJ hstrip hDl hDr (fun {u v} E ps hE => hA (u := u) (v := v) E ps hE) E ps hE

end KitBV

end SymPlGH.Paper.Section14Record
