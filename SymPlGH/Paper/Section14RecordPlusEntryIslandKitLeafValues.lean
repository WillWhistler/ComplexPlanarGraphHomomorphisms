module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRootPorts
public import SymPlGH.Paper.Section14RecordPlusEntryDecoderLeaf

/-!
# The pieces of a listed readout leaf at the kit (Section 14.10; Lemma 14.37)

A listed readout with no absorbed crossing, its colour leg without reader, is the readout leaf of the tree relation
(`wrapOcc_readoutLeafC`). At the kit the pairing of the strand with its dual expands to the identity pairing and is
plain (`kit_cap`); the enlarged leaf of a side on a word of old letters expands to the rail of the word and is plain
(`kit_dl`): its value is that of the crossing of the colour wire with the word followed by the equality tensor of two
legs. The readout coupon and the decoder coupon of the route of its label have the same entries
(`kit_readout_expValue`, `kitDec_expValue`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A listed readout whose colour leg has no reader is the readout leaf of the tree relation.** -/
theorem wrapOcc_readoutLeafC (lg : ℕ → Letter → CExpr P.R.signature) (kr : Fin P.R.signature.coupons) (A : Letter)
    (Zw : Word) (pA : ℕ × Bool) (h0 : lg 0 A = .identity pA) :
    Cat.wrapOcc ws lg kr [A] Zw = readoutLeafC pA (Cat.emptyAddr ws, false) kr lg Zw := by
  simp only [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, h0, List.length_singleton, readoutLeafC]
  rw [readsAt_eq_legChain]

theorem expandVars_cap_of {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
    {p : ℕ × Bool} {W : Word} (hW : portWordAt ws p = W) {e : OExpr S ((WordNode.dualWord W ++ W).map X.letterOf) []}
    (he : X.cap W = some e) : CExpr.expandVars X ws (.cap p) = some (⟨_, _, e⟩, []) := by
  subst hW
  simp [CExpr.expandVars, he]

theorem expandVars_table_of {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
    {l : ℕ} {p r : ℕ × Bool} {U W : Word} (hU : portWordAt ws p = U) (hW : portWordAt ws r = W)
    {e : OExpr S (U.map X.letterOf) (W.map X.letterOf)} (he : X.table l U W = some e) :
    CExpr.expandVars X ws (.table l p r) = some (⟨_, _, e⟩, []) := by
  subst hU hW
  simp [CExpr.expandVars, he]

theorem allCoupons_readsOn {n : ℕ} {S : CouponSignature n} (p : Fin S.coupons → Prop) :
    ∀ w : List (Fin n), Expr.AllCoupons p (readsOn (S := S) w)
  | [] => trivial
  | _ :: w => (allCoupons_castSource p _ _).mpr ⟨trivial, allCoupons_readsOn p w⟩

theorem allCoupons_readCap_single {n : ℕ} {S : CouponSignature n} (p : Fin S.coupons → Prop) (lo : Letter → Fin n)
    (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []) (a : Letter)
    (h : Expr.AllCoupons p (letterCap a)) : Expr.AllCoupons p (readCap lo letterCap [a]) := by
  refine ⟨allCoupons_readsOn _ _, ?_⟩
  rw [wordCap]
  exact (allCoupons_castSource _ _ _).mpr ⟨⟨⟨trivial, h⟩, trivial⟩, (allCoupons_castSource _ _ _).mpr trivial⟩

theorem allCoupons_letterCapOf {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (p : Fin R.signature.coupons → Prop)
    (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (a : Letter)
    (h : p (datumCap R (lo a))) : Expr.AllCoupons p (letterCapOf lo hdual a) :=
  (allCoupons_castTarget _ _ _).mpr ((allCoupons_castSource _ _ _).mpr h)

theorem plainAt_readCapOf {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H] (dim : Fin R.letters → ℕ) (σ : Fin R.letters → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (R.signature.output k)) (WordIdx dim (R.signature.input k)) L.K)
    (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (a : Letter)
    (h : PlainCoupon dim σ P mat (datumCap R (lo a))) :
    PlainAt dim σ P mat (readCap lo (letterCapOf lo hdual) [a]) :=
  (plainAt_of_coupons dim σ P mat _ (allCoupons_readCap_single _ lo _ a (allCoupons_letterCapOf _ lo hdual a h))).2

theorem flatten_map_of_singletons {W : Word} (f : Letter → Word) (hf : ∀ a ∈ W, f a = [a]) : (W.map f).flatten = W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
      simp only [List.map_cons, List.flatten_cons, hf a List.mem_cons_self,
        ih fun b hb => hf b (List.mem_cons_of_mem _ hb), List.singleton_append]

theorem valid_singleton_inv {D : ℕ → ℕ} {a : Letter} {l : List ℕ} (h : Valid D [a] l) : ∃ z, l = [z] ∧ z < D a.1 := by
  match l, h with
  | [z], .cons hz .nil => exact ⟨z, rfl, hz⟩

theorem idxList_castWord {n : ℕ} {dim : Fin n → ℕ} {u u' : List (Fin n)} (h : u = u') (x : WordIdx dim u) :
    idxList dim u' (cast (congrArg (WordIdx dim) h) x) = idxList dim u x := by
  subst h
  rfl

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
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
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
local notation "𝐏" => (routeLifted (plusTD X (routeTyping X) (kitExtra X B V))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).passage
  (plusTD_laws X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐌" => routeMat (plusCore X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐀𝐕" => 𝐐.X.letterOf ((𝐂).colourLetter s true)
set_option hygiene false in
local notation "𝐀𝐚" => 𝐐.X.letterOf ((𝐂).colourLetter s false)
set_option hygiene false in
local notation "𝐑𝐬" => railFn (𝐋).dim (𝕋).q ((𝕋).pass s) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
  (𝐐.X.letterOf ((𝐂).colourLetter s true)) (𝐐.X.letterOf ((𝐂).colourLetter s false))
set_option hygiene false in
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X B V) (kitIslandTable X B V)

set_option maxHeartbeats 1000000 in
/-- **The pairing of the dual colour wire at the kit**: the cap on a port of the dual colour letter expands to the
identity pairing `A Aᵛ → []`, plain at every right lift. -/
theorem kit_cap (s : Bool) (ws : WordProgram)
    (tbl : ℕ → (u v : Word) → Option (OExpr 𝐐.R.signature (u.map 𝐐.X.letterOf) (v.map 𝐐.X.letterOf)))
    (ws₂ : WordProgram) (pV : ℕ × Bool) (hpV : portWordAt ws₂ pV = [(𝐂).colourLetter s true]) :
    ∃ Ecap : OExpr 𝐐.R.signature [𝐀𝐚, 𝐀𝐕] [],
      CExpr.expandVars { 𝐐.X with table := tbl } ws₂ (.cap pV) = some (⟨[𝐀𝐚, 𝐀𝐕], [], Ecap⟩, []) ∧
      PlainAt (𝐋).dim (𝐋).σ 𝐏 (plusRD X (routeTyping X) 𝐱).signatureMat Ecap ∧
      ∀ x, Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat Ecap () x =
        (fun (c : WordIdx 𝐐.R.letterDim [𝐀𝐚]) (c' : WordIdx 𝐐.R.letterDim [𝐀𝐕]) =>
          if c.1.val = c'.1.val then (1 : (routeLetters X).K.K) else 0)
          (appendEquiv 𝐐.R.letterDim [𝐀𝐚] [𝐀𝐕] x).1 (appendEquiv 𝐐.R.letterDim [𝐀𝐚] [𝐀𝐕] x).2 := by
  have h := pieceHyps_kit X B V ws
  have hl : (𝐂).Listed [(𝐂).colourLetter s true] := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact leaf_colourLetter_mem (𝐂) s true
  obtain ⟨e, he, hm⟩ := h.turns.cap [(𝐂).colourLetter s true] (h.dfits hl)
  have hd : (WordNode.dualWord [(𝐂).colourLetter s true] ++ [(𝐂).colourLetter s true]).map 𝐐.X.letterOf =
      [𝐀𝐚, 𝐀𝐕] := by
    simp [WordNode.dualWord, PlusCatalogue.colourLetter]
  refine ⟨castSource hd e, ?_, ?_, ?_⟩
  · rw [expandVars_cap_of (X := { 𝐐.X with table := tbl }) hpV he, sigma_castSource_eq]
  · have he' : e = wordCapAt (plusLo X (routeTyping X) 𝐱)
        (letterCapOf (plusLo X (routeTyping X) 𝐱) ((plusCore X (routeTyping X) 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)))
        (fun _ => false) [(𝐂).colourLetter s true] := (Option.some.inj he).symm
    refine plainAt_castSource hd ?_
    rw [he', wordCapAt_noRail]
    have hσ₁ : (𝐋).σ (plusLo X (routeTyping X) 𝐱 ((𝐂).colourLetter s true)) = 1 := by
      rw [kitCatalogue_colourLetter]; exact kit_sigma_colour X (routeTyping X) 𝐱 s true
    have hσ₀ : (𝐋).σ ((plusRD X (routeTyping X) 𝐱).dual (plusLo X (routeTyping X) 𝐱 ((𝐂).colourLetter s true))) = 1 := by
      rw [← (plusCore X (routeTyping X) 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)]
      have : dualLetter ((𝐂).colourLetter s true) = (𝐂).colourLetter s false := by
        simp [dualLetter, PlusCatalogue.colourLetter]
      rw [this, kitCatalogue_colourLetter]; exact kit_sigma_colour X (routeTyping X) 𝐱 s false
    have hk : PlainCoupon (𝐋).dim (𝐋).σ 𝐏 (plusRD X (routeTyping X) 𝐱).signatureMat
        (datumCap (plusRD X (routeTyping X) 𝐱) (plusLo X (routeTyping X) 𝐱 ((𝐂).colourLetter s true))) := by
      refine ⟨?_, plusPlainAt_coupon X (routeTyping X) 𝐱 _ fun h' => absurd h' ?_⟩
      · rw [datumCap_input, datumCap_output]
        simp [wordPerm, hσ₀, hσ₁]
      · have e1 : (datumCap (plusRD X (routeTyping X) 𝐱) (plusLo X (routeTyping X) 𝐱 ((𝐂).colourLetter s true))).val =
            (plusRD X (routeTyping X) 𝐱).coupons + (plusRD X (routeTyping X) 𝐱).letters +
              (plusLo X (routeTyping X) 𝐱 ((𝐂).colourLetter s true)).val := rfl
        have e2 : (plusRD X (routeTyping X) 𝐱).coupons = (plusCore X (routeTyping X) 𝐱).coupons := rfl
        omega
    exact plainAt_readCapOf (R := plusRD X (routeTyping X) 𝐱) (𝐋).dim (𝐋).σ 𝐏 (plusRD X (routeTyping X) 𝐱).signatureMat (plusLo X (routeTyping X) 𝐱)
      ((plusCore X (routeTyping X) 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((𝐂).colourLetter s true) hk
  · intro x
    have hm' := mapRep_of_matC (Pd := 𝐐) (F := capRep 1) e (fun y x => by
      rw [hm y x]; simp only [List.length_singleton]; unfold capRep; split_ifs <;> simp)
    refine (value_castSource hd e () x).trans ?_
    refine (hm' () (cast (congrArg (WordIdx 𝐐.R.letterDim) hd.symm) x)).trans ?_
    rw [idxList_castWord hd.symm x]
    obtain ⟨x0, x1, ⟨⟩⟩ := x
    show capRep (K := (routeLetters X).K.K) 1 [] [x0.val, x1.val] = _
    unfold capRep
    by_cases hx : x0.val = x1.val
    · simp [hx, appendEquiv]
    · simp [hx, Ne.symm hx, appendEquiv]

set_option maxHeartbeats 1000000 in
/-- **The enlarged leaf of a side at the kit** on a word of old letters, read between the port words `[Aᵛ] Z [A]` and
`Z`, expands to the rail of the word, and is plain at every right lift: it has the value of the crossing of the colour
wire with the word followed by the equality tensor of two legs. -/
theorem kit_dl (s : Bool) (ws ws₂ : WordProgram) (Z : Word) (hZ : ∀ y ∈ Z, y.1 ∈ (𝕋).oldLetters) (p r : ℕ × Bool)
    (hp : portWordAt ws₂ p = [(𝐂).colourLetter s true] ++ (Z ++ [(𝐂).colourLetter s false]))
    (hr : portWordAt ws₂ r = Z) {kt : Fin 𝐐.R.signature.coupons} (htwo : (𝐂).eqTwo s = some kt) :
    ∃ Edl : OExpr 𝐐.R.signature ([𝐀𝐕] ++ (Z.map 𝐐.X.letterOf ++ [𝐀𝐚])) (Z.map 𝐐.X.letterOf),
      CExpr.expandVars { 𝐐.X with table := 𝐭𝐛𝐥 } ws₂ (.table ((kitEvalData X B V).labDl s) p r) =
        some (⟨_, _, Edl⟩, []) ∧
      PlainAt (𝐋).dim (𝐋).σ 𝐏 (plusRD X (routeTyping X) 𝐱).signatureMat Edl ∧
      ∀ o x, Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat Edl o x =
        railFn 𝐐.R.letterDim (𝕋).q ((𝕋).pass s) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
          𝐀𝐕 𝐀𝐚 (Z.map 𝐐.X.letterOf) o x := by
  have hct := kitCatalogue_colourLetter X B V s true
  have hcf := kitCatalogue_colourLetter X B V s false
  have hp' : portWordAt ws₂ p = [((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)]) := by
    rw [hp, hct, hcf]; rfl
  have htbl : 𝐭𝐛𝐥 ((kitEvalData X B V).labDl s) ([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])) Z =
      kitIslandTable X B V ((kitEvalData X B V).labDl s)
        ([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])) Z :=
    plusEvalTableT_ne X (routeTyping X) 𝐱 _ (coreLabel_ne X (.dl s)) _ _
  obtain ⟨E, hE, hv⟩ := kitIsland_expandsTo_dl X B V 𝐭𝐛𝐥 s Z hZ hp' hr htbl
  have hl : ([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])).map (plusLo X (routeTyping X) 𝐱) =
      [𝐀𝐕] ++ (Z.map 𝐐.X.letterOf ++ [𝐀𝐚]) := by
    rw [hct, hcf]; simp only [List.map_append, List.map_cons, List.map_nil]; rfl
  have h := pieceHyps_kit X B V ws
  have hZl : (𝐂).Listed Z := fun a ha => plusCatalogue_letters_mem X B V (hZ a ha)
  have hW : (𝐂).Listed ([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])) := by
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha | rfl
    · have := leaf_colourLetter_mem (𝐂) s true; rwa [hct] at this
    · exact hZl a ha
    · have := leaf_colourLetter_mem (𝐂) s false; rwa [hcf] at this
  have hdq : (𝕋).alphabet.dim ((𝕋).L.strand s) = (𝕋).q := by
    have h1 := h.fits ((𝕋).L.strand s, false) (hW _ (by simp))
    have h2 := kit_dim_colour X B V s false
    rw [hcf] at h2
    exact h1.symm.trans h2
  have hmap : MapRep 𝐐.R.letterDim 𝐐.R.signatureMat E (railBlockV (𝕋).q ((𝕋).pass s) Z) := by
    intro y x
    refine (hv y x).trans ?_
    show (𝕋).alphabet.coupon ((𝕋).islandLabel (.dl ((𝕋).L.strand s) Z))
        ([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])) Z (idxList 𝐐.R.letterDim (Z.map 𝐐.X.letterOf) y)
        (idxList 𝐐.R.letterDim (([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])).map 𝐐.X.letterOf) x) =
      railBlockV (𝕋).q ((𝕋).pass s) Z (idxList 𝐐.R.letterDim (Z.map 𝐐.X.letterOf) y)
        (idxList 𝐐.R.letterDim (([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])).map 𝐐.X.letterOf) x)
    have vx := valid_idxList _ (h.dfits hW) x
    have vy := valid_idxList _ (h.dfits hZl) y
    obtain ⟨i1, i2, hi, v1, v2⟩ :=
      (SymPlGH.Record.Direct.valid_append_iff (A := [((𝕋).L.strand s, true)]) (B := Z ++ [((𝕋).L.strand s, false)])).mp vx
    obtain ⟨w, i3, hi2, vw, v3⟩ := (SymPlGH.Record.Direct.valid_append_iff (A := Z) (B := [((𝕋).L.strand s, false)])).mp v2
    subst hi2
    obtain ⟨z, rfl, hz⟩ := valid_singleton_inv v1
    obtain ⟨xx, rfl, hx⟩ := valid_singleton_inv v3
    rw [hdq] at hz hx
    rw [hi, (𝕋).enlargedLeafLaw s Z z xx _ w hz hx vy vw]
    have hwl := valid_length vw
    unfold railBlockV
    simp only [List.singleton_append, List.headD_cons, List.drop_succ_cons, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    simp [hwl]
  have hU : (Z.map 𝐐.X.letterOf).map (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X))) = Z := by
    refine map_map_of_leftInv _ _ _ fun a ha => ?_
    exact RouteCoupons.nameLetterOf_lo (C := plusCore X (routeTyping X) 𝐱) (routeNames_old X (routeTyping X) _ (hZ a ha))
  have hval : ∀ o x, Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat (castSource hl E) o x =
      railFn 𝐐.R.letterDim (𝕋).q ((𝕋).pass s) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
        𝐀𝐕 𝐀𝐚 (Z.map 𝐐.X.letterOf) o x :=
    fun o x => value_eq_railFn _ _ hU _ ((mapRep_castSource _ _ _).mpr hmap) o x
  refine ⟨castSource hl E, hE.trans (congrArg (fun z => some (z, ([] : List ℕ))) (sigma_castSource_eq hl E).symm), ?_, hval⟩
  -- plainness, from the rail of the leaf ports of the word
  set Y := Z.map fun a => ((𝐂).leafAddr ws a, false) with hY
  have hb : ∀ q ∈ Y, (𝐂).PortOK ws q := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    refine ⟨(𝐂).leafAddr_lt ws a (hZl a ha), fun b hb => ?_⟩
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_leafAddr ws a (hZl a ha),
      List.mem_singleton] at hb
    subst hb
    rw [plusCatalogue_oldNames_eq]; exact hZ b ha
  have hYw : (Y.map (portWordAt ((𝐂).plusProgram ws))).flatten = Z := by
    rw [hY, List.map_map]
    refine flatten_map_of_singletons _ fun a ha => ?_
    simp only [Function.comp, portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_leafAddr ws a (hZl a ha)]
  have hold : ∀ a ∈ (Y.map (portWordAt ((𝐂).plusProgram ws))).flatten, a.1 ∈ (𝕋).oldLetters := by
    rw [hYw]; exact hZ
  obtain ⟨WL, ERL, ERR, ps, -, -, hvR, hpR⟩ := kit_root_rail X B V s ws Y hb hold htwo
  have key : ∀ W : Word, W = Z → ∀ (E' : OExpr 𝐐.R.signature ([𝐀𝐕] ++ (W.map 𝐐.X.letterOf ++ [𝐀𝐚]))
      (W.map 𝐐.X.letterOf)), (∀ o x, Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat E' o x =
        railFn 𝐐.R.letterDim (𝕋).q ((𝕋).pass s) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
          𝐀𝐕 𝐀𝐚 (W.map 𝐐.X.letterOf) o x) →
      PlainAt (𝐋).dim (𝐋).σ 𝐏 (plusRD X (routeTyping X) 𝐱).signatureMat E' →
      PlainAt (𝐋).dim (𝐋).σ 𝐏 (plusRD X (routeTyping X) 𝐱).signatureMat (castSource hl E) := by
    intro W hW E' hv' hpE
    subst hW
    have he : Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat (castSource hl E) =
        Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat E' := by
      ext o x; rw [hval o x, hv' o x]
    intro ρ
    have := hpE ρ
    exact he ▸ this
  exact key _ hYw (Expr.comp ERL ERR) hvR hpR

end KitBV

end SymPlGH.Paper.Section14Record
