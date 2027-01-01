module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLeafValues

/-!
# A listed readout leaf against its decoder at the kit (Section 14.10; Lemma 14.37)

The readout coupon of a listed readout of the route and the decoder coupon of its label have the same entries
(`kit_readout_expValue`, `kitDec_expValue`). A listed readout leaf with no absorbed crossing of a detached tree, its
colour leg without reader, and the enlarged leaf of its decoder in the island core match as trees
(`kit_treeMatch_leaf`): the decoder capped against the dual colour wire has the value of the readout after the
identification of the two colour wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open scoped BigOperators

section Generic

theorem idxList_appendEquiv_symm {n : ℕ} {dim : Fin n → ℕ} (u v : List (Fin n)) (x : WordIdx dim u)
    (y : WordIdx dim v) :
    idxList dim (u ++ v) ((appendEquiv dim u v).symm (x, y)) = idxList dim u x ++ idxList dim v y := by
  rw [idxList_append]
  simp

theorem value_cast_coupon {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ}
    {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜} {u v : List (Fin n)}
    {k : Fin S.coupons} (hu : S.input k = u) (hv : S.output k = v) {F : List ℕ → List ℕ → 𝕜}
    (hF : ExpValue dim mat (Expr.coupon k) F) (o : WordIdx dim v) (i : WordIdx dim u) :
    Expr.value dim mat (castSource hu (castTarget hv (Expr.coupon k))) o i = F (idxList dim v o) (idxList dim u i) := by
  subst hu hv
  exact hF o i

theorem crossWord_wordPorts_of {W : ℕ → Word} {leafP : Letter → ℕ × Bool} :
    ∀ (Z : Word), (∀ a ∈ Z, SymPlGH.Record.Direct.portWord W (leafP a) = [a]) →
      SymPlGH.Record.Direct.crossWord W (wordPorts leafP Z) = Z
  | [], _ => rfl
  | a :: Z, h => by
      have ih := crossWord_wordPorts_of Z fun b hb => h b (List.mem_cons_of_mem _ hb)
      simp only [wordPorts, List.map_cons, SymPlGH.Record.Direct.crossWord, List.flatMap_cons] at ih ⊢
      rw [h a List.mem_cons_self, ih]
      rfl

end Generic

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)

set_option maxHeartbeats 1600000 in
/-- **The readout coupon of a listed readout has the entries of the decoder of its label**, bent at the colour wire. -/
theorem kit_readout_expValue (B : KitBlocks X) (V : KitBanks B) {s : Bool} {k : ℕ}
    {kk : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).readout s k = some kk) :
    ExpValue (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat (Expr.coupon kk)
      (fun o i => (𝕋).alphabet.coupon (B.label s k) [] (B.wl (B.block s k) ++ [colourAt X (routeTyping X) s false])
        (o ++ i) []) := by
  have h' : keyAt X (routeTyping X) (kitExtra X B V) (readoutKey X B s k) [kitColour X s]
      (flatLetter B.wl (B.block s k, false)) = some kk := h
  exact keyAt_expValue X (routeTyping X) (kitExtra X B V) h'

/-- **The decoder coupon of the label of a listed readout** reads from the empty word, with the entries of the decoder
of the table on the string of its readout wire followed by the strand. -/
theorem kitDec_expValue (s : Bool) {d : ℕ} (hd : d ∈ (routeBlocks X).decs s)
    {kd : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (h : kitDec X (routeBlocks X) (routeBanks X) ((routeBlocks X).label s d) = some kd) :
    (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.input kd = [] ∧
    ExpValue (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).letterDim
      (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signatureMat (Expr.coupon kd)
      ((𝕋).alphabet.coupon ((routeBlocks X).label s d) []
        ((routeBlocks X).wl ((routeBlocks X).block s d) ++ [((𝕋).L.strand s, false)])) := by
  obtain ⟨v, hmem, hk⟩ := kitDec_eq_some X (routeBlocks X) (routeBanks X) h
  have hw := oldAt_words X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) hk
  have hm := oldAt_expValue X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) hk
  have hl := (routeBlocks X).labelMem s d hd
  have hold : (routeBlocks X).label s d ∉ (𝕋).oldLabels := by
    obtain ⟨x, hx, hxe⟩ := (TableLabel.mem_numbersWhere _ _).mp hl
    rw [← hxe]
    exact TableLabel.not_mem_numbersWhere_of (EvenTableInputs.decoder_not_old) (hxe ▸ hl)
  rw [mem_keys_occ] at hmem
  have hty := hmem.2
  unfold routeTypes at hty
  rw [ite_eq_right hold] at hty
  have hcl : closureTypes (𝕋) (𝕋).islandLabel (routeChartTypes X (routeTyping X)) ((routeBlocks X).label s d) = [] :=
    closureTypes_eq_nil fun s' ch _ he => ((𝕋).islandLabel_apart _).2.2.2.2.2.2 s |>.2.1 (he ▸ hl)
  simp only [routeKeyData, RouteKeyData.withClosures, RouteKeyData.withDecoders, routeKeyData₀, hcl,
    List.append_nil, List.nil_append, decoderTypesAt_of_mem hl] at hty
  have := decoderTypes_subsingleton X _ hty (routeBlocks_labelTyped X s hd)
  simp only [Prod.mk.injEq] at this
  rw [this.2] at hm
  exact ⟨hw.1, hm⟩

end Kit

section KitLeaf

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐋" => routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
set_option hygiene false in
local notation "𝐀" => (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).regAlgebra
  (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐏" => (routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).passage
  (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐌" => routeMat (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) 𝐟 𝐜
set_option hygiene false in
local notation "𝚷" => twistedResolution (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (plusTwist X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (kitIslandTable X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐀𝐕" => 𝐐.X.letterOf ((𝐂).colourLetter s true)
set_option hygiene false in
local notation "𝐀𝐚" => 𝐐.X.letterOf ((𝐂).colourLetter s false)
set_option hygiene false in
local notation "𝐑𝐬" => railFn (𝐋).dim (𝕋).q ((𝕋).pass s) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
  (𝐐.X.letterOf ((𝐂).colourLetter s true)) (𝐐.X.letterOf ((𝐂).colourLetter s false))

variable (Θ : Equiv.Perm (ClassVariant D DL DR C) → ∀ a, Fin (𝐐.readers a) →
    Matrix ((plusTDatum X (routeTyping X) 𝐱).Reg × WordIdx (𝐋).dim [a])
      ((plusTDatum X (routeTyping X) 𝐱).Reg × WordIdx (𝐋).dim [a]) (routeLetters X).K.K)

set_option maxHeartbeats 4000000 in
/-- **A listed readout leaf of a detached tree matches the enlarged leaf of its decoder at the kit**: a
local tensor of the tree with the words of a listed readout and no absorbed crossing, its legs those of `D⁺`, and the
enlarged leaf of the decoder of its label in the island core match as trees. -/
theorem kit_treeMatch_leaf (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (K : RecordKit) (r : Record)
    (starts : ℕ → ℕ → ℕ → Bool) (hS : StartsAux (𝐂) K r starts) {i : ℕ} {t : RTree} {w : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) {m : Letter} (hm : (K.detached t r.program w).src = [m])
    (s : Bool) (hs : (𝐂).side m = s) {kt : Fin 𝐐.R.signature.coupons} (htwo : (𝐂).eqTwo s = some kt)
    (ws₂ : WordProgram) (hws₂ : ∀ p : ℕ × Bool, p.1 < ((𝐂).plusProgram r.program).length →
      portWordAt ws₂ p = portWordAt ((𝐂).plusProgram r.program) p)
    (W : ℕ → Word) (hW : ∀ j < ((𝐂).plusProgram r.program).length, W j = ((𝐂).plusProgram r.program).word j)
    (base : ℕ) (g : GPTree) (lCl lCu lDp lSl : ℕ)
    (cp : Expr 𝐐.R.signature [𝐀𝐕] [𝐀𝐚])
    (hcp : ∀ o i, Expr.value (𝐋).dim 𝐌 cp o i = if o.1.val = i.1.val then 1 else 0)
    (hcpP : PlainAt (𝐋).dim (𝐋).σ 𝐏 (plusRD X (routeTyping X) 𝐱).signatureMat cp) :
    ∀ (k p j kk : ℕ) (F : CExpr 𝐐.R.signature),
      (j, [(𝐂).colourLetter s false], (𝐂).wl ((𝐂).readoutWire s k)) ∈ (RTree.localWords (𝐂) s t 2).1 →
      (𝐂).readoutMap r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) i s k 0 p j = some F →
      (𝐂).ReadoutCovered r.program s k 0 p →
      IslandPlaced (islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) base g
          ((𝐂).emptyAddr r.program, false) lCl lCu lDp lSl (𝐄.labDl s) (𝐄.decs s)) ws₂ W (𝐄.leafP r.program)
        ((𝐂).colourLetter s false) (𝐄.decZ s) kk (.dec k) →
      ∃ e, islandBody (islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) base g
          ((𝐂).emptyAddr r.program, false) lCl lCu lDp lSl (𝐄.labDl s) (𝐄.decs s)) (.dec (𝐄.decL s k) (𝐄.decZ s k)) kk =
          some e ∧
        TreeMatch 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := 𝐭𝐛𝐥 }
          ((𝐂).plusProgram r.program) ws₂ (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms))
          𝐀𝐕 𝐀𝐚 𝐑𝐬 cp F e := by
  subst hs
  intro k p j kk F hmem hF _ hpl
  set lg := (𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts with hlg
  have hw := legWords_of_mem_localWords (𝐂) K r hi hm hmem
  rw [PlusCatalogue.readoutMap] at hF
  unfold PlusCatalogue.occSelAt PlusCatalogue.occAt at hF
  obtain ⟨kr, hkr, rfl⟩ := Option.map_eq_some_iff.mp hF
  have hsel : Record.fwdOut (𝐂) K r i j 0 = false := by
    unfold Record.fwdOut; rw [hw]; simp [fwdOutLeg]
  have hbwd : Record.bwdOut (𝐂) K r i j 0 = false := by
    unfold Record.bwdOut; rw [hw]; simp
  have h0 : lg i j 0 ((𝐂).colourLetter ((𝐂).side m) false) =
      .identity ((𝐂).leafAddr r.program ((𝐂).colourLetter ((𝐂).side m) false), false) :=
    stdLegS_colour_of_legWords (𝐂) K r hS hw rfl hsel hbwd
  rw [wrapOcc_readoutLeafC (𝐂) r.program (lg i j) kr _ _ _ h0]
  -- the decoder
  obtain ⟨d, hd, hld, hwd⟩ := kit_readout_listed X 𝐁 𝐕 hkr
  obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.mp (kitDec_isSome X 𝐁 𝐕 _ k (by rw [hkr]; rfl))
  have hkd' : kitDec X 𝐁 𝐕 (𝐁.label ((𝐂).side m) d) = some kd := by rw [hld]; exact hkd
  obtain ⟨hkdi, hEd⟩ := kitDec_expValue X _ hd hkd'
  have hkdo := kitDec_output_of_readout X _ hkr hkd
  refine ⟨_, islandBody_dec _ _ kk _ hkd, ?_⟩
  -- the ports
  set I := islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m)) base g
    ((𝐂).emptyAddr r.program, false) lCl lCu lDp lSl (𝐄.labDl ((𝐂).side m)) (𝐄.decs ((𝐂).side m)) with hI
  have hAmem := leaf_colourLetter_mem (𝐂) ((𝐂).side m) false
  have hVmem := leaf_colourLetter_mem (𝐂) ((𝐂).side m) true
  have hct := kitCatalogue_colourLetter X 𝐁 𝐕 ((𝐂).side m) true
  have hcf := kitCatalogue_colourLetter X 𝐁 𝐕 ((𝐂).side m) false
  have hAbar : (((𝐂).colourLetter ((𝐂).side m) false).1, !((𝐂).colourLetter ((𝐂).side m) false).2) =
      (𝐂).colourLetter ((𝐂).side m) true := by
    rw [hct, hcf]; rfl
  have hWleaf : ∀ a ∈ (𝐂).letters, W ((𝐂).leafAddr r.program a) = [a] := fun a ha => by
    rw [hW _ (leafAddr_lt_plusProgram (𝐂) r.program _), (𝐂).word_leafAddr r.program _ ha]
  have hcw1 : ∀ a ∈ (𝐂).letters, SymPlGH.Record.Direct.portWord W (𝐄.leafP r.program a) = [a] := fun a ha => by
    unfold SymPlGH.Record.Direct.portWord; exact hWleaf a ha
  have hZl : ∀ a ∈ 𝐁.wl (𝐁.block ((𝐂).side m) k), a ∈ (𝐂).letters := fun a ha =>
    (𝐂).wl_listed ((𝐂).readoutWire ((𝐂).side m) k) a ha
  have hZo : ∀ a ∈ 𝐁.wl (𝐁.block ((𝐂).side m) k), a.1 ∈ (𝕋).oldLetters := fun a ha =>
    flatLetter_old X 𝐁 ((𝐂).readoutWire ((𝐂).side m) k) a ha
  have hcross : SymPlGH.Record.Direct.crossWord W (wordPorts (𝐄.leafP r.program) (𝐁.wl (𝐁.block ((𝐂).side m) k))) =
      𝐁.wl (𝐁.block ((𝐂).side m) k) := crossWord_wordPorts_of _ fun a ha => hcw1 a (hZl a ha)
  have hsplit : ∀ l1 l2 : List (ℕ × Bool), SymPlGH.Record.Direct.crossWord W (l1 ++ l2) =
      SymPlGH.Record.Direct.crossWord W l1 ++ SymPlGH.Record.Direct.crossWord W l2 := fun _ _ =>
    List.flatMap_append
  have hsingle : ∀ a ∈ (𝐂).letters, SymPlGH.Record.Direct.crossWord W [𝐄.leafP r.program a] = [a] := fun a ha => by
    simp only [SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hcw1 a ha
  obtain ⟨hpw0, hpw1⟩ := islandPlaced_dec hpl
  have hpw : portWordAt ws₂ (I.wp kk) = 𝐁.wl (𝐁.block ((𝐂).side m) k) := hpw0.trans hcross
  have hp1 : portWordAt ws₂ (I.wp (kk + 1)) = [(𝐂).colourLetter ((𝐂).side m) true] ++
      (𝐁.wl (𝐁.block ((𝐂).side m) k) ++ [(𝐂).colourLetter ((𝐂).side m) false]) := by
    have hcross' : SymPlGH.Record.Direct.crossWord W (wordPorts (𝐄.leafP r.program) (𝐄.decZ ((𝐂).side m) k)) =
        𝐁.wl (𝐁.block ((𝐂).side m) k) := hcross
    rw [hpw1, hsplit, hsplit, hcross', hAbar, hsingle _ hVmem, hsingle _ hAmem]
  have hlt : ∀ a, ((𝐂).leafAddr r.program a, false).1 < ((𝐂).plusProgram r.program).length := fun a =>
    leafAddr_lt_plusProgram (𝐂) r.program a
  have hpV : portWordAt ws₂ I.aV = [(𝐂).colourLetter ((𝐂).side m) true] := by
    show portWordAt ws₂ ((𝐂).leafAddr r.program
      (((𝐂).colourLetter ((𝐂).side m) false).1, !((𝐂).colourLetter ((𝐂).side m) false).2), false) = _
    rw [hAbar, hws₂ _ (hlt _)]
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_leafAddr r.program _ hVmem]
  have hpa : portWordAt ws₂ (I.a, false) = [(𝐂).colourLetter ((𝐂).side m) false] := by
    show portWordAt ws₂ ((𝐂).leafAddr r.program ((𝐂).colourLetter ((𝐂).side m) false), false) = _
    rw [hws₂ _ (hlt _)]
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_leafAddr r.program _ hAmem]
  have hpe : portWordAt ws₂ I.empty = [] := by
    show portWordAt ws₂ ((𝐂).emptyAddr r.program, false) = _
    rw [hws₂ _ (emptyAddr_lt_plusProgram (𝐂) r.program)]
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_emptyAddr r.program]
  have hpA : (portWordAt ((𝐂).plusProgram r.program)
      ((𝐂).leafAddr r.program ((𝐂).colourLetter ((𝐂).side m) false), false)).map 𝐐.X.letterOf =
      [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_leafAddr r.program _ hAmem, List.map_cons,
      List.map_nil]
  have hpE : (portWordAt ((𝐂).plusProgram r.program) ((𝐂).emptyAddr r.program, false)).map 𝐐.X.letterOf = [] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_emptyAddr r.program, List.map_nil]
  -- the pieces
  obtain ⟨Ecap, hcapX, hcapP, hcapv⟩ := kit_cap X 𝐁 𝐕 ((𝐂).side m) r.program 𝐭𝐛𝐥 ws₂ I.aV hpV
  obtain ⟨Edl, hdlX, hdlP, hdlv⟩ := kit_dl X 𝐁 𝐕 ((𝐂).side m) r.program ws₂ _ hZo (I.wp (kk + 1)) (I.wp kk) hp1 hpw
    htwo
  have hrw := (𝐂).readout_words ((𝐂).side m) k kr hkr
  have hkdo' : (plusRD X (routeTyping X) 𝐱).signature.output kd =
      (𝐁.wl (𝐁.block ((𝐂).side m) k)).map (plusLo X (routeTyping X) 𝐱) ++
        [plusLo X (routeTyping X) 𝐱 ((𝐂).colourLetter ((𝐂).side m) false)] := by
    rw [hkdo, List.map_append, hcf]; rfl
  have hσv : (𝐋).σ (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)) = 1 := by
    rw [hct]; exact kit_sigma_colour X (routeTyping X) 𝐱 _ true
  have hσa : (𝐋).σ (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)) = 1 := by
    rw [hcf]; exact kit_sigma_colour X (routeTyping X) 𝐱 _ false
  have E1 : ExpValue (𝐋).dim (plusRD X (routeTyping X) 𝐱).signatureMat (Expr.coupon kd)
      ((𝕋).alphabet.coupon (𝐁.label ((𝐂).side m) d) []
        (𝐁.wl (𝐁.block ((𝐂).side m) d) ++ [((𝕋).L.strand ((𝐂).side m), false)])) := hEd
  have E2 : ExpValue (𝐋).dim (plusRD X (routeTyping X) 𝐱).signatureMat (Expr.coupon kr)
      (fun o i => (𝕋).alphabet.coupon (𝐁.label ((𝐂).side m) k) []
        (𝐁.wl (𝐁.block ((𝐂).side m) k) ++ [colourAt X (routeTyping X) ((𝐂).side m) false]) (o ++ i) []) :=
    kit_readout_expValue X 𝐁 𝐕 hkr
  have hdec : ∀ (o : WordIdx (𝐋).dim ((𝐁.wl (𝐁.block ((𝐂).side m) k)).map 𝐐.X.letterOf))
      (x : WordIdx (𝐋).dim [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)]),
      Expr.value (𝐋).dim (plusRD X (routeTyping X) 𝐱).signatureMat (castSource hkdi (castTarget hkdo' (Expr.coupon kd)))
        ((appendEquiv (𝐋).dim ((𝐁.wl (𝐁.block ((𝐂).side m) k)).map 𝐐.X.letterOf)
          [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)]).symm (o, x)) () =
      Expr.value (𝐋).dim (plusRD X (routeTyping X) 𝐱).signatureMat
        (castSource hrw.1 (castTarget hrw.2 (Expr.coupon kr))) o x := by
    intro o x
    refine (value_cast_coupon hkdi hkdo' E1 _ _).trans (Eq.trans ?_ (value_cast_coupon hrw.1 hrw.2 E2 o x).symm)
    have hidx := idxList_appendEquiv_symm (dim := (𝐋).dim) ((𝐁.wl (𝐁.block ((𝐂).side m) k)).map 𝐐.X.letterOf)
      [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)] o x
    refine Eq.trans (congrArg (fun z => (𝕋).alphabet.coupon (𝐁.label ((𝐂).side m) d) []
      (𝐁.wl (𝐁.block ((𝐂).side m) d) ++ [((𝕋).L.strand ((𝐂).side m), false)]) z []) hidx) ?_
    rw [hld, hwd]
    rfl
  have hcapv' : ∀ x, Expr.value (𝐋).dim (plusRD X (routeTyping X) 𝐱).signatureMat Ecap () x =
      (fun (c : WordIdx (𝐋).dim [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)])
          (c' : WordIdx (𝐋).dim [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)]) =>
        if c.1.val = c'.1.val then (1 : (routeLetters X).K.K) else 0)
        (appendEquiv (𝐋).dim [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)]
          [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)] x).1
        (appendEquiv (𝐋).dim [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)]
          [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)] x).2 := hcapv
  have hdlv' : ∀ o x, Expr.value (𝐋).dim (plusRD X (routeTyping X) 𝐱).signatureMat Edl o x =
      railFn (𝐋).dim (𝕋).q ((𝕋).pass ((𝐂).side m)) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
        (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)) (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false))
        ((𝐁.wl (𝐁.block ((𝐂).side m) k)).map 𝐐.X.letterOf) o x := hdlv
  have hcp' : ∀ o i, Expr.value (𝐋).dim (plusRD X (routeTyping X) 𝐱).signatureMat cp o i =
      if o.1.val = i.1.val then 1 else 0 := hcp
  intro u v E ps hE
  exact matchAt_decoderLeaf (A := 𝐀) (Pi := 𝚷) (code := 𝐐.code) (hr := 𝐐.readers_le) (X := 𝐐.X)
    (Xe := { 𝐐.X with table := 𝐭𝐛𝐥 }) (ws := (𝐂).plusProgram r.program) (ws' := ws₂) (fc := kitForced X 𝐁 𝐕)
    (c₁ := 𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms))
    (R := railFn (𝐋).dim (𝕋).q ((𝕋).pass ((𝐂).side m))
      (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
      (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)) (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)))
    (cp := cp)
    (fun t => twistedResolution_complete (plusTD_laws X (routeTyping X) 𝐱) (plusTwist_laws X (routeTyping X) 𝐱) t)
    readers_complete hσv hσa (lg i j) (𝐁.wl (𝐁.block ((𝐂).side m) k)) kr kd
    ((𝐂).leafAddr r.program ((𝐂).colourLetter ((𝐂).side m) false), false) ((𝐂).emptyAddr r.program, false)
    I.aV (I.wp kk) I.empty (I.wp (kk + 1)) (I.wp kk) I.a (𝐄.labDl ((𝐂).side m)) hpA hpE
    (fun o a' _ => legPiece_stdLegS (𝐂) r.program _ _ i j o a')
    (fun o a' ha => legExp_stdLegS (𝐂) r.program _ _ i j o a' (hZl a' ha)) hrw.1 hrw.2
    (kit_readout_not_forced X 𝐁 𝐕 _ k kr hkr) (by rw [hpV]; rfl) (by rw [hpa]; rfl) (by rw [hpw]) (by rw [hpe]; rfl)
    hkdi hkdo' Ecap hcapX hcapP
    (fun (c : WordIdx (𝐋).dim [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)])
      (c' : WordIdx (𝐋).dim [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)]) =>
        if c.1.val = c'.1.val then (1 : (routeLetters X).K.K) else 0) hcapv' Edl hdlX hdlP hdlv' hcpP (fun o v => Finset.sum_congr rfl fun x _ => by
      refine (congrArg (HMul.hMul _) (hdec o x)).trans ?_
      exact (mul_comm _ _).trans (congrArg (HMul.hMul _) (hcp' x v).symm)) E ps hE

end KitLeaf

end SymPlGH.Paper.Section14Record
