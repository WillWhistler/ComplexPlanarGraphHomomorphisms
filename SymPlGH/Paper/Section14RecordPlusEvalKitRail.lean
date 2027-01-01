module

public import SymPlGH.Paper.Section14RecordPlusEntryRailValues
public import SymPlGH.Paper.Section14RecordPlusEntryEvalCross

/-!
# The values of the rail and of the identification of the colour wires at the kit (Section 14.10; Lemma 14.23)

At the route the crossing of the colour wire `A` of a side with an old letter `y` from its right has the strand blocks
of the table at `y` (`crossOneR_strandBlock`), and so has the read crossing with the one-letter word `y`
(`crossWordR_single_mapRep`): the table of the crossings of `D⁺` crosses every old letter by its strand block
(`plusTableT_cross`, `kit_crossesBy`). At the kit the rail of the leaves of a word of old letters has the entries of the
strand block of the word, from the leg `Aᵛ` to the leg `A` (`kit_railC_value`), and the identification of the dual
colour wire with the colour wire is the identity pairing (`kit_copyIdOpt_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open scoped Kronecker BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **The entries of a crossing of the colour from the right with an old letter** are the strand blocks at the letter,
in the field of the letters. -/
theorem plusCrossR_entryK (s : Bool) (y : Letter) (hy : y.1 ∈ (routeTable X R).oldLetters)
    (h : PlusKey.cross s false true false y ∈ plusKeysAt X R ex) (m a' a i : ℕ) :
    (plusCore X R ex).couponTable (plusKeyIdx X R ex (.cross s false true false y) h) [m, a'] [a, i] =
      (routeTable X R).pass s y i m a' a := by
  rw [plusCross_table]
  show (routeTable X R).pass s (dualLetter y) m i a a' = _
  exact (routeTable X R).mate s y hy m i a a'

/-- **The crossing of the colour from the right with an old letter** has the strand block of the letter: at the
output `(m, a')` and the input `(a, i)` the entry `h^y_(i m)(a', a)`. -/
theorem crossOneR_strandBlock (s : Bool) (y : Letter) (hy : y.1 ∈ (routeTable X R).oldLetters)
    {e : OExpr (plusRD X R ex).signature [plusLo X R ex y, plusLo X R ex (colourAt X R s false)]
      [plusLo X R ex (colourAt X R s false), plusLo X R ex y]}
    (he : crossOneR X R ex s false false y = some e) :
    MapRep (plusRD X R ex).letterDim (plusRD X R ex).signatureMat e
      (fun o i => (routeTable X R).pass s y (i.getD 1 0) (o.headD 0) (o.getD 1 0) (i.headD 0)) := by
  unfold crossOneR at he
  split_ifs at he with hk
  obtain rfl := Option.some.inj he
  have hm := (plusCore X R ex).mapRep_tableCoupon (conj := 𝐜) (RingHom.id _)
    (fun _ => rfl) (plusCore_rangeSection X R ex) (plusKeyIdx X R ex _ hk)
  have key : MapRep (plusRD X R ex).letterDim (plusRD X R ex).signatureMat
      (castSource (by simp [plusWords]) (castTarget (by simp [plusWords]) (keyExpr X R ex _ hk)) :
        OExpr (plusRD X R ex).signature [plusLo X R ex y, plusLo X R ex (colourAt X R s false)]
          [plusLo X R ex (colourAt X R s false), plusLo X R ex y])
      (fun o i => (plusCore X R ex).couponTable (plusKeyIdx X R ex _ hk) o i) := by
    rw [mapRep_castSource, mapRep_castTarget]
    unfold keyExpr
    rw [mapRep_castTarget, mapRep_castSource]
    exact hm
  refine key.congr fun yo xi => ?_
  obtain ⟨p, q', ⟨⟩⟩ := yo
  obtain ⟨r, t, ⟨⟩⟩ := xi
  exact plusCrossR_entryK X R ex s y hy hk p.val q'.val r.val t.val

/-- **The crossing of the colour from the right with a one-letter word** has the strand block of the letter. -/
theorem crossWordR_single_mapRep (s : Bool) (y : Letter) (hy : y.1 ∈ (routeTable X R).oldLetters)
    {e : OExpr (plusRD X R ex).signature (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [y]).map (plusLo X R ex))}
    (he : crossWordR X R ex s false false [y] = some e) :
    MapRep (plusRD X R ex).letterDim (plusRD X R ex).signatureMat e
      (fun o i => (routeTable X R).pass s y (i.getD 1 0) (o.headD 0) (o.getD 1 0) (i.headD 0)) := by
  unfold crossWordR at he
  cases h1 : crossOneR X R ex s false false y with
  | none => rw [h1] at he; cases he
  | some e₁ =>
    rw [h1] at he
    obtain rfl := Option.some.inj he
    have m1 := crossOneR_strandBlock X R ex s y hy h1
    rw [mapRep_castSource, mapRep_castTarget]
    refine MapRep.congr (mapRep_comp (mapRep_tensor (mapRep_id _) ((mapRep_castSource _ _ _).mpr (mapRep_id _)))
      ((mapRep_castSource _ _ _).mpr (mapRep_tensor m1 (mapRep_id _)))) fun yo xi => ?_
    obtain ⟨p, q', ⟨⟩⟩ := yo
    obtain ⟨r, t, ⟨⟩⟩ := xi
    rw [show idxList (plusRD X R ex).letterDim
        ([plusLo X R ex (colourAt X R s false), plusLo X R ex y] ++ List.map (plusLo X R ex) [])
        ((p, q', PUnit.unit) : WordIdx _ ([plusLo X R ex (colourAt X R s false), plusLo X R ex y] ++
          List.map (plusLo X R ex) [])) = [p.val, q'.val] from rfl]
    rw [show idxList (plusRD X R ex).letterDim
        ([plusLo X R ex y] ++ List.map (plusLo X R ex) ([] ++ [colourAt X R s false]))
        ((r, t, PUnit.unit) : WordIdx _ ([plusLo X R ex y] ++ List.map (plusLo X R ex) ([] ++
          [colourAt X R s false]))) = [r.val, t.val] from rfl]
    show lsum (plusRD X R ex).letterDim [plusLo X R ex y, plusLo X R ex (colourAt X R s false)] _ = _
    simp only [lsum_cons, lsum_nil, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq,
      and_true, List.take_nil, List.drop_nil]
    rw [Finset.sum_eq_single r (fun b _ hb => by
      have : ¬ (b.val = r.val) := fun e => hb (Fin.ext e)
      simp [this]) (by simp)]
    rw [Finset.sum_eq_single t (fun b _ hb => by
      have : ¬ (b.val = t.val) := fun e => hb (Fin.ext e)
      simp [this]) (by simp)]
    simp

/-- **The read crossing of the colour of a side with an old letter** in the table of the crossings: the table of
`D⁺` at the label of the crossings, from the letter followed by the colour to the colour followed by the letter, has the
strand block of the letter. -/
theorem plusTableT_cross (s : Bool) (y : Letter) (hy : y.1 ∈ (routeTable X R).oldLetters)
    (hn : y.1 ∈ (routeKeyData X R).names) :
    ∃ E, plusTableT X R ex (plusTrLabel X R) [y, colourAt X R s false] [colourAt X R s false, y] = some E ∧
      MapRep (plusRD X R ex).letterDim (plusRD X R ex).signatureMat E
        (fun o i => (routeTable X R).pass s y (i.getD 1 0) (o.headD 0) (o.getD 1 0) (i.headD 0)) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp
    (crossWordR_isSome X R ex s false false [y] (fun a ha => by rw [List.mem_singleton.mp ha]; exact hn))
  obtain ⟨e', he', hv⟩ := crossReadR_value X R ex s [y] he
  have hm := crossWordR_single_mapRep X R ex s y hy he
  have hm' : MapRep (plusRD X R ex).letterDim (plusRD X R ex).signatureMat e'
      (fun o i => (routeTable X R).pass s y (i.getD 1 0) (o.headD 0) (o.getD 1 0) (i.headD 0)) :=
    fun yo xi => by rw [hv]; exact hm yo xi
  have hS : crossTableS X R ex s [y, colourAt X R s false] [colourAt X R s false, y] =
      some (castSource rfl (castTarget rfl e')) := by
    unfold crossTableS
    rw [dif_pos ⟨⟨rfl, rfl⟩, fun a ha => by rw [List.mem_singleton.mp ha]; exact hy⟩]
    show (crossReadR X R ex s [y]).map _ = _
    rw [he']
    rfl
  have hne : ∀ s' : Bool, s' ≠ s → crossTableS X R ex s' [y, colourAt X R s false] [colourAt X R s false, y] = none := by
    intro s' hs
    unfold crossTableS
    rw [dif_neg]
    rintro ⟨⟨h1, -⟩, -⟩
    have h2 : colourAt X R s false = colourAt X R s' false := by
      simpa using h1
    have h3 : (routeTable X R).L.strand s = (routeTable X R).L.strand s' := congrArg Prod.fst h2
    apply hs
    cases s <;> cases s'
    · rfl
    · exact absurd (by simpa [PhysicalLabels.strand] using h3) (routeStrands_ne X R)
    · exact absurd (by simpa [PhysicalLabels.strand] using h3.symm) (routeStrands_ne X R)
    · rfl
  refine ⟨castSource rfl (castTarget rfl e'), ?_, ?_⟩
  · unfold plusTableT crossTable
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    cases s
    · rw [hS]; rfl
    · rw [hne false (by decide), hS]; rfl
  · rw [mapRep_castSource, mapRep_castTarget]
    exact hm'

end Route

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

theorem plusCatalogue_crossLabel : (plusCatalogue X B V).crossLabel = plusTrLabel X (routeTyping X) := by
  unfold plusCatalogue
  rfl

theorem kitCatalogue_colourLetter (s c : Bool) :
    (plusCatalogue X B V).colourLetter s c = colourAt X (routeTyping X) s c := by
  have h : (plusCatalogue X B V).colour s = kitColour X s := by
    unfold plusCatalogue
    rfl
  unfold PlusCatalogue.colourLetter
  rw [h]
  cases c <;> rfl

theorem plusCatalogue_letters_mem {y : Letter} (hy : y.1 ∈ (𝕋).oldLetters) : y ∈ (plusCatalogue X B V).letters := by
  rw [plusCatalogue_letters_eq]
  exact mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ hy)

/-- **The table of the crossings of `D⁺` at the kit crosses every old letter by its strand block.** -/
theorem kit_crossesBy (s : Bool) {y : Letter} (hy : y.1 ∈ (𝕋).oldLetters) :
    CrossesBy (plusCatalogue X B V) (plusX X (routeTyping X) (kitExtra X B V))
      (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat s false ((𝕋).pass s) y := by
  refine ⟨plusCatalogue_letters_mem X B V hy, ?_⟩
  rw [plusCatalogue_crossLabel, kitCatalogue_colourLetter]
  exact plusTableT_cross X (routeTyping X) (kitExtra X B V) s y hy (routeNames_old X (routeTyping X) _ hy)

theorem kit_colour_dim (s c : Bool) :
    (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      (plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s c)) = (𝕋).q := by
  rw [plus_letterDim_lo X (routeTyping X) (kitExtra X B V) (by
    obtain ⟨hL, hR, -⟩ := routeNames_phys X (routeTyping X)
    cases s
    · exact hL
    · exact hR)]
  exact (𝕋).dim_strand s

/-- **The rail of the leaves of a word of old letters at the kit** (form with the variables of the equality tensor of
two legs): from `Aᵛ w A` to `w`, at the output `r` and the input `z :: (u ++ [x])`, the entry is the strand block
`h^w_(x z)(r, u)` of the word, the strand entering at `z` on the leg `Aᵛ` and leaving at `x` on the leg `A`. -/
theorem kit_railC_value (s : Bool) (ws : WordProgram) (w : Word) (hw : ∀ y ∈ w, y.1 ∈ (𝕋).oldLetters)
    {two : CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature}
    (htwo : (plusCatalogue X B V).twoC ws s = some two) :
    ∃ (E : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature
        (([colourAt X (routeTyping X) s true] ++ (w ++ [colourAt X (routeTyping X) s false])).map
          (plusLo X (routeTyping X) (kitExtra X B V)))
        (w.map (plusLo X (routeTyping X) (kitExtra X B V)))) (ps : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (kitExtra X B V)) ((plusCatalogue X B V).plusProgram ws)
          ((plusCatalogue X B V).railC ws s two ((plusCatalogue X B V).leafPorts ws w)) = some (⟨_, _, E⟩, ps) ∧
        ExpValue (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim
          (routeMat (plusCore X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜) E (railBlockV (𝕋).q ((𝕋).pass s) w) := by
  unfold PlusCatalogue.twoC at htwo
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp htwo
  have hw' := (plusCatalogue X B V).eqTwo_words s k hk
  have hcol := kitCatalogue_colourLetter X B V
  obtain ⟨E2, ps2, h2e, h2⟩ := wrapOcc_idLegs_value (plusCatalogue X B V) ws (plusX X (routeTyping X) (kitExtra X B V))
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat k
    [(plusCatalogue X B V).colourLetter s true, (plusCatalogue X B V).colourLetter s false] []
    (fun a ha => by
      rcases List.mem_pair.mp ha with rfl | rfl
      · exact leaf_colourLetter_mem _ s true
      · exact leaf_colourLetter_mem _ s false) (fun a ha => absurd ha List.not_mem_nil)
    (by rw [hw'.1]; rfl) (by rw [hw'.2]; rfl) (kit_eqTwo_value X B V s hk)
  have hd : (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      ((plusX X (routeTyping X) (kitExtra X B V)).letterOf ((plusCatalogue X B V).colourLetter s true)) =
      (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      ((plusX X (routeTyping X) (kitExtra X B V)).letterOf ((plusCatalogue X B V).colourLetter s false)) := by
    rw [hcol, hcol]
    exact (kit_colour_dim X B V s true).trans (kit_colour_dim X B V s false).symm
  obtain ⟨E, ps, hE, hv⟩ := railC_leaf_value (plusCatalogue X B V) ws (plusX X (routeTyping X) (kitExtra X B V))
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat s ((𝕋).pass s) w
    (fun y hy => kit_crossesBy X B V s (hw y hy)) hd _ h2e h2
  have hN : (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      ((plusX X (routeTyping X) (kitExtra X B V)).letterOf ((plusCatalogue X B V).colourLetter s false)) = (𝕋).q := by
    rw [hcol]
    exact kit_colour_dim X B V s false
  obtain ⟨E', hE', hv'⟩ := expandVars_retype (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat hE
    (u := ([colourAt X (routeTyping X) s true] ++ (w ++ [colourAt X (routeTyping X) s false])).map
      (plusLo X (routeTyping X) (kitExtra X B V)))
    (v := w.map (plusLo X (routeTyping X) (kitExtra X B V))) (by rw [hcol, hcol]; rfl) rfl
  refine ⟨E', ps, hE', (hv' _).mpr ?_⟩
  exact MapRep.congr hv fun _ _ =>
    congrFun (congrFun (congrArg (fun N => railBlockV N ((𝕋).pass s) w) hN) _) _

/-- **The identification of the dual colour wire with the colour wire at the kit** (`Aᵛ → A`, form with the variables
of the equality tensors) is the identity pairing. -/
theorem kit_copyIdOpt_value (s : Bool) (ws : WordProgram) {cp : CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature}
    (hcp : (plusCatalogue X B V).copyIdOpt ws s = some cp) :
    ∃ (E : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature
        [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s true)]
        [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false)]) (ps : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (kitExtra X B V)) ((plusCatalogue X B V).plusProgram ws) cp =
          some (⟨_, _, E⟩, ps) ∧
        ExpValue (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim
          (routeMat (plusCore X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜) E (fun o i => if o = i then 1 else 0) := by
  unfold PlusCatalogue.copyIdOpt at hcp
  obtain ⟨k₁, hk₁, hcp⟩ := Option.bind_eq_some_iff.mp hcp
  obtain ⟨k₃, hk₃, hcp⟩ := Option.bind_eq_some_iff.mp hcp
  obtain ⟨two, htwo, rfl⟩ := Option.map_eq_some_iff.mp hcp
  unfold PlusCatalogue.twoC at htwo
  obtain ⟨k₂, hk₂, rfl⟩ := Option.map_eq_some_iff.mp htwo
  have hcol := kitCatalogue_colourLetter X B V
  have hA := leaf_colourLetter_mem (plusCatalogue X B V) s false
  have hAv := leaf_colourLetter_mem (plusCatalogue X B V) s true
  have w1 := (plusCatalogue X B V).eqOne_words s k₁ hk₁
  have w3 := (plusCatalogue X B V).eqDup_words s k₃ hk₃
  have w2 := (plusCatalogue X B V).eqTwo_words s k₂ hk₂
  obtain ⟨E1, ps1, h1e, h1⟩ := wrapOcc_idLegs_value (plusCatalogue X B V) ws (plusX X (routeTyping X) (kitExtra X B V))
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat k₁ [] [(plusCatalogue X B V).colourLetter s false]
    (fun a ha => absurd ha List.not_mem_nil) (fun a ha => by rw [List.mem_singleton.mp ha]; exact hA)
    (by rw [w1.1]; rfl) (by rw [w1.2]; rfl) (kit_eqOne_value X B V s hk₁)
  obtain ⟨E3, ps3, h3e, h3⟩ := wrapOcc_idLegs_value (plusCatalogue X B V) ws (plusX X (routeTyping X) (kitExtra X B V))
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat k₃ [(plusCatalogue X B V).colourLetter s false]
    [(plusCatalogue X B V).colourLetter s false, (plusCatalogue X B V).colourLetter s false]
    (fun a ha => by rw [List.mem_singleton.mp ha]; exact hA)
    (fun a ha => by rcases List.mem_pair.mp ha with rfl | rfl <;> exact hA)
    (by rw [w3.1]; rfl) (by rw [w3.2]; rfl) (kit_eqDup_value X B V s hk₃)
  obtain ⟨E2, ps2, h2e, h2⟩ := wrapOcc_idLegs_value (plusCatalogue X B V) ws (plusX X (routeTyping X) (kitExtra X B V))
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat k₂
    [(plusCatalogue X B V).colourLetter s true, (plusCatalogue X B V).colourLetter s false] []
    (fun a ha => by rcases List.mem_pair.mp ha with rfl | rfl; exacts [hAv, hA]) (fun a ha => absurd ha List.not_mem_nil)
    (by rw [w2.1]; rfl) (by rw [w2.2]; rfl) (kit_eqTwo_value X B V s hk₂)
  have hd : (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      ((plusX X (routeTyping X) (kitExtra X B V)).letterOf ((plusCatalogue X B V).colourLetter s true)) =
      (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      ((plusX X (routeTyping X) (kitExtra X B V)).letterOf ((plusCatalogue X B V).colourLetter s false)) := by
    rw [hcol, hcol]
    exact (kit_colour_dim X B V s true).trans (kit_colour_dim X B V s false).symm
  obtain ⟨E, ps, hE, hv⟩ := copyIdC_value (plusCatalogue X B V) ws (plusX X (routeTyping X) (kitExtra X B V))
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat s hd h1e h3e h2e h1 h3 h2
  obtain ⟨E', hE', hv'⟩ := expandVars_retype (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat hE
    (u := [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s true)])
    (v := [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false)])
    (by rw [hcol]; rfl) (by rw [hcol]; rfl)
  exact ⟨E', ps, hE', (hv' _).mpr hv⟩

/-- **The equality tensor of three legs of the colour wire of a side is COPY**: its entries are those of the COPY
coupon of the table on its three legs, the input first. -/
theorem kit_eqDup_copy (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).eqDup s = some k) :
    ExpValue (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat (Expr.coupon k)
      (fun o i => (𝕋).alphabet.coupon (𝕋).L.copy [] [((𝕋).L.strand s, false), ((𝕋).L.strand s, false),
        ((𝕋).L.strand s, false)] (i ++ o) []) := by
  have hm := kit_eqDup_value X B V s h
  have hw := (plusCatalogue X B V).eqDup_words s k h
  have hm' := (expValue_castTarget _ hw.2 _ _ _).mpr ((expValue_castSource _ hw.1 _ _ _).mpr hm)
  refine (expValue_castSource _ hw.1 _ _ _).mp ((expValue_castTarget _ hw.2 _ _ _).mp ?_)
  intro yo xi
  refine (hm' yo xi).trans ?_
  obtain ⟨c₁, c₂, ⟨⟩⟩ := yo
  obtain ⟨c, ⟨⟩⟩ := xi
  show (if [c₁.val, c₂.val] = [c.val] ++ [c.val] then (1 : (routeLetters X).K.K) else 0) =
    (𝕋).alphabet.coupon (𝕋).L.copy [] _ ([c.val] ++ [c₁.val, c₂.val]) []
  rw [ReplayTable.alphabet_copy]
  by_cases h1 : c₁.val = c.val <;> by_cases h2 : c₂.val = c.val <;> simp [allEqual_three, h1, h2]

/-- **The equality tensor of one leg with its leg without reader at the kit**, `[] → A`, has the entry `1`. -/
theorem kit_wrapOne_value (s : Bool) (ws : WordProgram)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons} (hk : (plusCatalogue X B V).eqOne s = some k) :
    ∃ (E : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature []
        [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false)]) (ps : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (kitExtra X B V)) ((plusCatalogue X B V).plusProgram ws)
          ((plusCatalogue X B V).wrapOcc ws ((plusCatalogue X B V).idLegs ws) k []
            [(plusCatalogue X B V).colourLetter s false]) = some (⟨_, _, E⟩, ps) ∧
        ExpValue (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim
          (routeMat (plusCore X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜) E (fun _ _ => 1) := by
  have w1 := (plusCatalogue X B V).eqOne_words s k hk
  have hA := leaf_colourLetter_mem (plusCatalogue X B V) s false
  obtain ⟨E, ps, hE, hv⟩ := wrapOcc_idLegs_value (plusCatalogue X B V) ws (plusX X (routeTyping X) (kitExtra X B V))
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat k [] [(plusCatalogue X B V).colourLetter s false]
    (fun a ha => absurd ha List.not_mem_nil) (fun a ha => by rw [List.mem_singleton.mp ha]; exact hA)
    (by rw [w1.1]; rfl) (by rw [w1.2]; rfl) (kit_eqOne_value X B V s hk)
  obtain ⟨E', hE', hv'⟩ := expandVars_retype (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat hE (u := [])
    (v := [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false)])
    rfl (by rw [kitCatalogue_colourLetter]; rfl)
  exact ⟨E', ps, hE', (hv' _).mpr hv⟩

/-- **The equality tensor of three legs with its legs without readers at the kit**, `A → A A`, is COPY. -/
theorem kit_wrapDup_value (s : Bool) (ws : WordProgram)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons} (hk : (plusCatalogue X B V).eqDup s = some k) :
    ∃ (E : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature
        [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false)]
        [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false),
          plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false)]) (ps : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (kitExtra X B V)) ((plusCatalogue X B V).plusProgram ws)
          ((plusCatalogue X B V).wrapOcc ws ((plusCatalogue X B V).idLegs ws) k [(plusCatalogue X B V).colourLetter s false]
            [(plusCatalogue X B V).colourLetter s false, (plusCatalogue X B V).colourLetter s false]) =
          some (⟨_, _, E⟩, ps) ∧
        ExpValue (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim
          (routeMat (plusCore X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜) E
          (fun o i => (𝕋).alphabet.coupon (𝕋).L.copy [] [((𝕋).L.strand s, false), ((𝕋).L.strand s, false),
            ((𝕋).L.strand s, false)] (i ++ o) []) := by
  have w3 := (plusCatalogue X B V).eqDup_words s k hk
  have hA := leaf_colourLetter_mem (plusCatalogue X B V) s false
  obtain ⟨E, ps, hE, hv⟩ := wrapOcc_idLegs_value (plusCatalogue X B V) ws (plusX X (routeTyping X) (kitExtra X B V))
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat k [(plusCatalogue X B V).colourLetter s false]
    [(plusCatalogue X B V).colourLetter s false, (plusCatalogue X B V).colourLetter s false]
    (fun a ha => by rw [List.mem_singleton.mp ha]; exact hA)
    (fun a ha => by rcases List.mem_pair.mp ha with rfl | rfl <;> exact hA)
    (by rw [w3.1]; rfl) (by rw [w3.2]; rfl) (kit_eqDup_copy X B V s hk)
  obtain ⟨E', hE', hv'⟩ := expandVars_retype (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat hE
    (u := [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false)])
    (v := [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false),
      plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false)])
    (by rw [kitCatalogue_colourLetter]; rfl) (by rw [kitCatalogue_colourLetter]; rfl)
  exact ⟨E', ps, hE', (hv' _).mpr hv⟩

/-- **The equality tensor of two legs with its legs without readers at the kit**, `Aᵛ A → []`, is the identity
pairing. -/
theorem kit_wrapTwo_value (s : Bool) (ws : WordProgram) {two : CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature}
    (htwo : (plusCatalogue X B V).twoC ws s = some two) :
    ∃ (E : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature
        [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s true),
          plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false)] []) (ps : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (kitExtra X B V)) ((plusCatalogue X B V).plusProgram ws) two =
          some (⟨_, _, E⟩, ps) ∧
        ExpValue (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim
          (routeMat (plusCore X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜) E
          (fun o i => if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0) := by
  unfold PlusCatalogue.twoC at htwo
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp htwo
  have w2 := (plusCatalogue X B V).eqTwo_words s k hk
  have hA := leaf_colourLetter_mem (plusCatalogue X B V) s false
  have hAv := leaf_colourLetter_mem (plusCatalogue X B V) s true
  obtain ⟨E, ps, hE, hv⟩ := wrapOcc_idLegs_value (plusCatalogue X B V) ws (plusX X (routeTyping X) (kitExtra X B V))
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat k
    [(plusCatalogue X B V).colourLetter s true, (plusCatalogue X B V).colourLetter s false] []
    (fun a ha => by rcases List.mem_pair.mp ha with rfl | rfl; exacts [hAv, hA]) (fun a ha => absurd ha List.not_mem_nil)
    (by rw [w2.1]; rfl) (by rw [w2.2]; rfl) (kit_eqTwo_value X B V s hk)
  obtain ⟨E', hE', hv'⟩ := expandVars_retype (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
    (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat hE
    (u := [plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s true),
      plusLo X (routeTyping X) (kitExtra X B V) (colourAt X (routeTyping X) s false)]) (v := [])
    (by rw [kitCatalogue_colourLetter, kitCatalogue_colourLetter]; rfl) rfl
  exact ⟨E', ps, hE', (hv' _).mpr hv⟩

end Kit

end SymPlGH.Paper.Section14Record
