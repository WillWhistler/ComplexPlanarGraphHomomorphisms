module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitValues
public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeForest
public import SymPlGH.Paper.Section14RecordPlusEntryIslandEqForced
public import SymPlGH.Paper.Section14RecordPlusEntryIslandForcedWrap
public import SymPlGH.Paper.Section14RecordPlusEntryPlainLifted
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTable
public import SymPlGH.Paper.Section14RecordPlusEvalKitRail
public import SymPlGH.Paper.Section14RecordPlusEntryKitForced
public import SymPlGH.Paper.Section14RecordPlusEvalKitValues

/-!
# The product step of the island comparison at the kit (Lemma 14.37, Section 14.10)

At the kit the coevaluation of the colour wire of a side is plain (`kit_bond`), the colour letters have permutation
one, and the equality tensor of three legs, the split of the enlarged COPY and the rail have the values of the product
step.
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
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H] {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}

theorem bond_of_plain_eq {a aV aV' : Fin n} (h : aV' = aV) (hσa : σ a = 1) (hσv : σ aV = 1)
    (hd : dim a = dim aV) (dc : Matrix (WordIdx dim [a, aV']) (WordIdx dim []) 𝕜)
    (hdv : ∀ (x : Fin (dim a)) (y : Fin (dim aV')), dc (x, y, ()) () = if x.val = y.val then 1 else 0)
    (hplain : ∀ ρ : H, Plain (wordPassageAt σ P [] (leftLift σ [] ρ)) (wordPassageAt σ P [a, aV']
      (leftLift σ [a, aV'] ρ)) dc) :
    ∀ (l : H) (t s₂ : Λ) (k : WordIdx dim [a]) (k' : WordIdx dim [aV]),
      ∑ m, ∑ s, (wordPassageAt σ P [a] l).cinv (t, k) (m, s) *
          (wordPassageAt σ P [aV] l).cinv (s, k') (railE hd m, s₂) =
        if t = s₂ ∧ railE hd k = k' then 1 else 0 := by
  subst h
  exact bond_of_plain hσa hσv hd dc hdv hplain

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
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X)

/-- **The colour letters have permutation one** at the lifted letters. -/
theorem kit_sigma_colour (s c : Bool) : (𝐋).σ (plusLo X R ex (colourAt X R s c)) = 1 :=
  plusSigma_colour X R ex s c

theorem kit_colour_dims (s : Bool) :
    (𝐋).dim (plusLo X R ex (colourAt X R s false)) = (𝐋).dim (plusLo X R ex (colourAt X R s true)) := by
  show (plusRD X R ex).letterDim _ = (plusRD X R ex).letterDim _
  rw [plus_letterDim_lo X R ex (routeStrand_names X R s).1, plus_letterDim_lo X R ex (routeStrand_names X R s).1]
  rfl

/-- **The coevaluation of the colour wire of a side is plain** (the bond premise of the product step). -/
theorem kit_bond (s : Bool) :
    ∀ (l : Equiv.Perm (ClassVariant D DL DR C)) (t s₂ : (plusTDatum X R ex).Reg)
      (k : WordIdx (𝐋).dim [plusLo X R ex (colourAt X R s false)])
      (k' : WordIdx (𝐋).dim [plusLo X R ex (colourAt X R s true)]),
      ∑ m, ∑ s', (wordPassageAt (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) [plusLo X R ex (colourAt X R s false)]
          l).cinv (t, k) (m, s') *
        (wordPassageAt (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) [plusLo X R ex (colourAt X R s true)] l).cinv
          (s', k') (railE (kit_colour_dims X R ex s) m, s₂) =
        if t = s₂ ∧ railE (kit_colour_dims X R ex s) k = k' then 1 else 0 :=
  bond_of_plain_eq (aV' := dualAt (plusLo X R ex (colourAt X R s false)))
    ((plusCore X R ex).lo_dual (colourAt X R s false)).symm (kit_sigma_colour X R ex s false)
    (kit_sigma_colour X R ex s true) (kit_colour_dims X R ex s)
    (((plusCore X R ex).datum 𝐟 𝐜).cup (plusLo X R ex (colourAt X R s false)))
    (fun x y => (plusCore X R ex).cupsGenuine (plusCore_rangeSection X R ex) _ x y)
    (fun ρ => routeLifted_plain_cup (plusTD X R ex) (routePerm X) (plusTD_laws X R ex) (plusCore X R ex)
      (tablePerm_dual D DL DR C X.fixed X.finite) (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex) _ ρ)

end Kit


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
local notation "𝐋𝐍𝐤" => RouteLiftNat (plusCore X (routeTyping X) (kitExtra X B V))
  (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X (routeTyping X) (kitExtra X B V))
  (plusTwist X (routeTyping X) (kitExtra X B V))

variable (Θ : Equiv.Perm (ClassVariant D DL DR C) → ∀ a, Fin (𝐐.readers a) →
    Matrix ((plusTDatum X (routeTyping X) 𝐱).Reg × WordIdx (𝐋).dim [a])
      ((plusTDatum X (routeTyping X) 𝐱).Reg × WordIdx (𝐋).dim [a]) (routeLetters X).K.K)

theorem isIdChain_readsAt_idLegs (ws : WordProgram) : ∀ (off : ℕ) (w : Word),
    isIdChain ((𝐂).readsAt ws ((𝐂).idLegs ws) off w) = true
  | _, [] => rfl
  | off, a :: w => by
      simp only [PlusCatalogue.readsAt, PlusCatalogue.idLegs, isIdChain]
      exact isIdChain_readsAt_idLegs ws (off + 1) w

/-- **A natural coupon with its legs without readers at the kit**: one variable, the value of its coupon, the zero
partial sum off the label `1` and at `1` the partial sum without the mark, one forced unit. -/
theorem kit_forcedWrap (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ws : WordProgram) {k : Fin 𝐐.R.signature.coupons} (hk : (𝐋𝐍𝐤) k) (u v : Word)
    (hu : ∀ a ∈ u, a ∈ (𝐂).letters) (hv : ∀ a ∈ v, a ∈ (𝐂).letters) (hin : 𝐐.R.signature.input k = u.map 𝐐.X.letterOf)
    (hout : 𝐐.R.signature.output k = v.map 𝐐.X.letterOf) {F : List ℕ → List ℕ → 𝐐.L.K}
    (hF : ExpValue 𝐐.R.letterDim 𝐐.R.signatureMat (Expr.coupon k) F) :
    ∃ (E : OExpr 𝐐.R.signature (u.map 𝐐.X.letterOf) (v.map 𝐐.X.letterOf)) (p : ℕ),
      CExpr.expandVars 𝐐.X ((𝐂).plusProgram ws) ((𝐂).wrapOcc ws ((𝐂).idLegs ws) k u v) = some (⟨_, _, E⟩, [p]) ∧
      ExpValue 𝐐.R.letterDim 𝐐.R.signatureMat E F ∧
      (∀ ρ t, t ≠ 𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms) → liftSum 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le ρ E [p] [t] = 0) ∧
      (∀ ρ, liftSum 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le ρ E [p] [𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)] =
        liftSum 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le ρ E [] []) ∧
      wrapUnits ((𝐂).wrapOcc ws ((𝐂).idLegs ws) k u v) =
        [(k, chainFlags ((𝐂).readsAt ws ((𝐂).idLegs ws) 0 u), chainFlags ((𝐂).readsAt ws ((𝐂).idLegs ws) u.length v))] ∧
      WrapUnit.nVars (k, chainFlags ((𝐂).readsAt ws ((𝐂).idLegs ws) 0 u),
        chainFlags ((𝐂).readsAt ws ((𝐂).idLegs ws) u.length v)) = 1 := by
  obtain ⟨E, ps, hE, hval⟩ := wrapOcc_idLegs_value (𝐂) ws 𝐐.X 𝐐.R.signatureMat k u v hu hv hin hout hF
  obtain ⟨p, rfl, hz, he⟩ := forcedWrap_lift (A := 𝐀) (dim := (𝐋).dim) (σ := (𝐋).σ) (P := 𝐏) (mat := 𝐌)
    (Pi := 𝚷) (readers := 𝐐.readers) (Θ := Θ) (code := 𝐐.code) (hr := 𝐐.readers_le)
    (fun t => twistedResolution_complete (plusTD_laws X (routeTyping X) 𝐱) (plusTwist_laws X (routeTyping X) 𝐱) t)
    readers_complete (isIdChain_readsAt_idLegs X B V ws 0 u) (isIdChain_readsAt_idLegs X B V ws u.length v) k 1
    (fun ρ g hg => kit_liftTerm_eq_zero_of_liftNatural X B V 𝐐.readers Θ hk ρ g hg) E ps hE
  obtain ⟨hw, hn⟩ := wrapUnits_forcedWrap (isIdChain_readsAt_idLegs X B V ws 0 u)
    (isIdChain_readsAt_idLegs X B V ws u.length v) k
  exact ⟨E, p, hE, hval, hz, he, hw, hn⟩

set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐀𝐕" => 𝐐.X.letterOf ((𝐂).colourLetter s true)
set_option hygiene false in
local notation "𝐀𝐚" => 𝐐.X.letterOf ((𝐂).colourLetter s false)
set_option hygiene false in
local notation "𝐑𝐬" => railFn (𝐋).dim (𝕋).q ((𝕋).pass s) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
  (𝐐.X.letterOf ((𝐂).colourLetter s true)) (𝐐.X.letterOf ((𝐂).colourLetter s false))

theorem kit_dim_colour (s c : Bool) : (𝐋).dim (𝐐.X.letterOf ((𝐂).colourLetter s c)) = (𝕋).q := by
  rw [kitCatalogue_colourLetter]
  exact kit_colour_dim X B V s c

set_option maxHeartbeats 2000000 in
/-- **The product step of the island comparison at the kit**: the equality tensor of three legs after two trees side
by side matches the split of the enlarged COPY after the two enlarged trees, when they match. -/
theorem kit_treeMatch_prod (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (s : Bool)
    {kd : Fin 𝐐.R.signature.coupons} (hkd : (𝐂).eqDup s = some kd) (ws ws' : WordProgram)
    (tbl : ℕ → (u v : Word) → Option (OExpr 𝐐.R.signature (u.map 𝐐.X.letterOf) (v.map 𝐐.X.letterOf)))
    (htbl : tbl ((kitEvalData X B V).labDp s) (enlargedLegWord ((𝕋).L.strand s))
        (enlargedLegWord ((𝕋).L.strand s) ++ enlargedLegWord ((𝕋).L.strand s)) =
      kitIslandTable X B V ((kitEvalData X B V).labDp s) (enlargedLegWord ((𝕋).L.strand s))
        (enlargedLegWord ((𝕋).L.strand s) ++ enlargedLegWord ((𝕋).L.strand s)))
    (pl ql : ℕ × Bool) (hpl : portWordAt ws' pl = enlargedLegWord ((𝕋).L.strand s))
    (hql : portWordAt ws' ql = enlargedLegWord ((𝕋).L.strand s) ++ enlargedLegWord ((𝕋).L.strand s))
    (cp : Expr 𝐐.R.signature [𝐀𝐕] [𝐀𝐚])
    (hcp : ∀ o i, Expr.value (𝐋).dim 𝐌 cp o i = if o.1.val = i.1.val then 1 else 0)
    {Fa Fb ea eb : CExpr 𝐐.R.signature}
    (hA : TreeMatch 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := tbl }
      ((𝐂).plusProgram ws) ws' (kitForced X B V) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)) 𝐀𝐕 𝐀𝐚 𝐑𝐬 cp
      Fa ea)
    (hB : TreeMatch 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := tbl }
      ((𝐂).plusProgram ws) ws' (kitForced X B V) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)) 𝐀𝐕 𝐀𝐚 𝐑𝐬 cp
      Fb eb) :
    TreeMatch 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := tbl }
      ((𝐂).plusProgram ws) ws' (kitForced X B V) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)) 𝐀𝐕 𝐀𝐚 𝐑𝐬 cp
      (.comp ((𝐂).wrapOcc ws ((𝐂).idLegs ws) kd [(𝐂).colourLetter s false]
        [(𝐂).colourLetter s false, (𝐂).colourLetter s false]) (.tensor Fa Fb))
      (.comp (.table ((kitEvalData X B V).labDp s) pl ql) (.tensor ea eb)) := by
  have hw := (𝐂).eqDup_words s kd hkd
  have hA' := leaf_colourLetter_mem (𝐂) s false
  obtain ⟨Edup, pd, hdX, hdv, hdz, hde, hdU, hdn⟩ := kit_forcedWrap X B V Θ readers_complete ws
    (kitEqDup_liftNatural X B V s hkd) [(𝐂).colourLetter s false]
    [(𝐂).colourLetter s false, (𝐂).colourLetter s false]
    (fun a ha => by rw [List.mem_singleton.mp ha]; exact hA')
    (fun a ha => by rcases List.mem_pair.mp ha with rfl | rfl <;> exact hA') (by rw [hw.1]; rfl) (by rw [hw.2]; rfl)
    (kit_eqDup_value X B V s hkd)
  obtain ⟨Edp, hEdp, hvdp⟩ := kitIsland_expandsTo_dp X B V tbl s hpl hql htbl
  have hV := kit_dim_colour X B V s true
  have hA2 := kit_dim_colour X B V s false
  have hσv : (𝐋).σ 𝐀𝐕 = 1 := by
    rw [kitCatalogue_colourLetter]; exact kit_sigma_colour X (routeTyping X) 𝐱 s true
  have hσa : (𝐋).σ 𝐀𝐚 = 1 := by
    rw [kitCatalogue_colourLetter]; exact kit_sigma_colour X (routeTyping X) 𝐱 s false
  set cop : ℕ → ℕ → ℕ → (routeLetters X).K.K := fun c c₁ c₂ => (𝕋).alphabet.coupon (𝕋).L.copy []
    [((𝕋).L.strand s, true), ((𝕋).L.strand s, true), ((𝕋).L.strand s, true)] [c, c₁, c₂] [] with hcopdef
  have hdp := splitValue_of_law (N := (𝕋).q) hV hA2 Edp hvdp cop
    (fun z c x z₁ c₁ x₁ z₂ c₂ x₂ => (𝕋).enlargedSplitLaw s z c x z₁ c₁ x₁ z₂ c₂ x₂)
  have hcop : ∀ c c₁ c₂, cop c c₁ c₂ = if c₁ = c ∧ c₂ = c then 1 else 0 := fun c c₁ c₂ => by
    simp only [hcopdef]
    rw [ReplayTable.alphabet_copy]
    simp only [SymPlGH.Record.Direct.allEqual_three]
  have hcopy := copyValue_of_law hV hA2 cp hcp Edup hdv cop hcop
  have hEdp' : CExpr.expandVars { 𝐐.X with table := tbl } ws' (.table ((kitEvalData X B V).labDp s) pl ql) =
      some (⟨[𝐀𝐕, 𝐀𝐕, 𝐀𝐚], [𝐀𝐕, 𝐀𝐕, 𝐀𝐚] ++ [𝐀𝐕, 𝐀𝐕, 𝐀𝐚], Edp⟩, []) := hEdp
  have hJ : ∀ (Ua Ub : List (Fin 𝐐.R.letters)) (o : WordIdx (𝐋).dim (Ua ++ Ub))
      (Xx : WordIdx (𝐋).dim ([𝐀𝐕] ++ ((Ua ++ Ub) ++ [𝐀𝐚]))), _ := fun Ua Ub o Xx => railFn_prod (g := (𝕋).pass s)
    (hiL := RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X))) hV hA2 Ua Ub o Xx
  have key := treeMatch_prod
    (fun t => twistedResolution_complete (plusTD_laws X (routeTyping X) 𝐱) (plusTwist_laws X (routeTyping X) 𝐱) t)
    readers_complete hσv hσa _ Edup pd hdX _ hdU (kitForced_eqDup X B V s hkd) hdn hdz hde _ pl ql Edp hEdp'
    (railE (hA2.trans hV.symm)) (fun c c₁ c₂ : WordIdx (𝐋).dim [𝐀𝐕] => cop c.1.val c₁.1.val c₂.1.val) hdp hcopy
    hJ (kit_bond X (routeTyping X) 𝐱 s) (Fa := Fa) (Fb := Fb) (ea := ea) (eb := eb)
  have hA3 : TreeMatch 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := tbl }
      ((𝐂).plusProgram ws) ws' (kitForced X B V) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)) 𝐀𝐕 𝐀𝐚
      (railFn (𝐋).dim (𝕋).q ((𝕋).pass s) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X))) 𝐀𝐕 𝐀𝐚)
      cp Fa ea := hA
  have k1 := key hA3
  intro u v E ps hE
  exact k1 (fun E ps h => hB E ps h) E ps hE

set_option maxHeartbeats 1000000 in
/-- **The bracketing step of the island comparison at the kit**: a forest bracketed on the right matches when the
forest bracketed on the left does. -/
theorem kit_treeMatch_reassoc (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (s : Bool)
    {kd : Fin 𝐐.R.signature.coupons} (hkd : (𝐂).eqDup s = some kd) (ws ws' : WordProgram)
    (tbl : ℕ → (u v : Word) → Option (OExpr 𝐐.R.signature (u.map 𝐐.X.letterOf) (v.map 𝐐.X.letterOf)))
    (cp : Expr 𝐐.R.signature [𝐀𝐕] [𝐀𝐚]) {FA FB FC e : CExpr 𝐐.R.signature}
    (hAa : VarsAcc 𝐐.X ((𝐂).plusProgram ws) 𝐀𝐚 FA) (hBa : VarsAcc 𝐐.X ((𝐂).plusProgram ws) 𝐀𝐚 FB)
    (hCa : VarsAcc 𝐐.X ((𝐂).plusProgram ws) 𝐀𝐚 FC)
    (h : TreeMatch 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := tbl }
      ((𝐂).plusProgram ws) ws' (kitForced X B V) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)) 𝐀𝐕 𝐀𝐚 𝐑𝐬 cp
      (.comp ((𝐂).wrapOcc ws ((𝐂).idLegs ws) kd [(𝐂).colourLetter s false]
        [(𝐂).colourLetter s false, (𝐂).colourLetter s false]) (.tensor FA
        (.comp ((𝐂).wrapOcc ws ((𝐂).idLegs ws) kd [(𝐂).colourLetter s false]
          [(𝐂).colourLetter s false, (𝐂).colourLetter s false]) (.tensor FB FC)))) e) :
    TreeMatch 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := tbl }
      ((𝐂).plusProgram ws) ws' (kitForced X B V) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)) 𝐀𝐕 𝐀𝐚 𝐑𝐬 cp
      (.comp ((𝐂).wrapOcc ws ((𝐂).idLegs ws) kd [(𝐂).colourLetter s false]
        [(𝐂).colourLetter s false, (𝐂).colourLetter s false]) (.tensor
        (.comp ((𝐂).wrapOcc ws ((𝐂).idLegs ws) kd [(𝐂).colourLetter s false]
          [(𝐂).colourLetter s false, (𝐂).colourLetter s false]) (.tensor FA FB)) FC)) e := by
  have hw := (𝐂).eqDup_words s kd hkd
  have hA' := leaf_colourLetter_mem (𝐂) s false
  obtain ⟨Edup, pd, hdX, hdv, hdz, hde, hdU, hdn⟩ := kit_forcedWrap X B V Θ readers_complete ws
    (kitEqDup_liftNatural X B V s hkd) [(𝐂).colourLetter s false]
    [(𝐂).colourLetter s false, (𝐂).colourLetter s false]
    (fun a ha => by rw [List.mem_singleton.mp ha]; exact hA')
    (fun a ha => by rcases List.mem_pair.mp ha with rfl | rfl <;> exact hA') (by rw [hw.1]; rfl) (by rw [hw.2]; rfl)
    (kit_eqDup_value X B V s hkd)
  intro u v E ps hE
  exact treeMatch_reassoc (R := 𝐑𝐬) (cp := cp) (Xe := { 𝐐.X with table := tbl }) (ws' := ws')
    (fun t => twistedResolution_complete (plusTD_laws X (routeTyping X) 𝐱) (plusTwist_laws X (routeTyping X) 𝐱) t)
    readers_complete _ Edup pd hdX _ hdU (kitForced_eqDup X B V s hkd) hdn hdz hde
    (dupCoassoc_of_value Edup hdv) (fun {u v} E ps hE => hAa (u := u) (v := v) E ps hE)
    (fun {u v} E ps hE => hBa (u := u) (v := v) E ps hE) (fun {u v} E ps hE => hCa (u := u) (v := v) E ps hE)
    (fun {u v} E ps hE => h (u := u) (v := v) E ps hE) E ps hE

/-- **The variables of the equality tensor of three legs followed by two trees at the kit** are those of its local
tensors. -/
theorem kit_varsAcc_dup (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (s : Bool)
    {kd : Fin 𝐐.R.signature.coupons} (hkd : (𝐂).eqDup s = some kd) (ws : WordProgram)
    {FA FB : CExpr 𝐐.R.signature} (hA : VarsAcc 𝐐.X ((𝐂).plusProgram ws) 𝐀𝐚 FA)
    (hB : VarsAcc 𝐐.X ((𝐂).plusProgram ws) 𝐀𝐚 FB) :
    VarsAcc 𝐐.X ((𝐂).plusProgram ws) 𝐀𝐚
      (.comp ((𝐂).wrapOcc ws ((𝐂).idLegs ws) kd [(𝐂).colourLetter s false]
        [(𝐂).colourLetter s false, (𝐂).colourLetter s false]) (.tensor FA FB)) := by
  have hw := (𝐂).eqDup_words s kd hkd
  have hA' := leaf_colourLetter_mem (𝐂) s false
  obtain ⟨Edup, pd, hdX, -, -, -, hdU, hdn⟩ := kit_forcedWrap X B V Θ readers_complete ws
    (kitEqDup_liftNatural X B V s hkd) [(𝐂).colourLetter s false]
    [(𝐂).colourLetter s false, (𝐂).colourLetter s false]
    (fun a ha => by rw [List.mem_singleton.mp ha]; exact hA')
    (fun a ha => by rcases List.mem_pair.mp ha with rfl | rfl <;> exact hA') (by rw [hw.1]; rfl) (by rw [hw.2]; rfl)
    (kit_eqDup_value X B V s hkd)
  intro u v E ps hE
  exact varsAcc_dup _ Edup pd hdX _ hdU hdn (fun {u v} E ps hE => hA (u := u) (v := v) E ps hE)
    (fun {u v} E ps hE => hB (u := u) (v := v) E ps hE) E ps hE

/-- **The unit of the enlarged COPY at the kit** (the unit premise of the root step): it passes the two rails and
starts the strand on the leg with the entry `1`. -/
theorem kit_unit (s : Bool) (ws' : WordProgram)
    (tbl : ℕ → (u v : Word) → Option (OExpr 𝐐.R.signature (u.map 𝐐.X.letterOf) (v.map 𝐐.X.letterOf)))
    (htbl : tbl ((kitEvalData X B V).labCu s) [((𝕋).L.strand s, true), ((𝕋).L.strand s, false)]
        (enlargedLegWord ((𝕋).L.strand s)) =
      kitIslandTable X B V ((kitEvalData X B V).labCu s) [((𝕋).L.strand s, true), ((𝕋).L.strand s, false)]
        (enlargedLegWord ((𝕋).L.strand s)))
    (pr pl : ℕ × Bool) (hpr : portWordAt ws' pr = [((𝕋).L.strand s, true), ((𝕋).L.strand s, false)])
    (hpl : portWordAt ws' pl = enlargedLegWord ((𝕋).L.strand s)) :
    ∃ Ecu : OExpr 𝐐.R.signature [𝐀𝐕, 𝐀𝐚] [𝐀𝐕, 𝐀𝐕, 𝐀𝐚],
      CExpr.expandVars { 𝐐.X with table := tbl } ws' (.table ((kitEvalData X B V).labCu s) pr pl) =
        some (⟨[𝐀𝐕, 𝐀𝐚], [𝐀𝐕, 𝐀𝐕, 𝐀𝐚], Ecu⟩, []) ∧
      ∀ m z, Expr.value (𝐋).dim 𝐌 Ecu m z =
        (if railLegV 𝐀𝐕 𝐀𝐚 m = (appendEquiv (𝐋).dim [𝐀𝐕] [𝐀𝐚] z).1 ∧
            railLegA 𝐀𝐕 𝐀𝐚 m = (appendEquiv (𝐋).dim [𝐀𝐕] [𝐀𝐚] z).2 then 1 else 0) *
          (fun _ : WordIdx (𝐋).dim [𝐀𝐕] => (1 : (routeLetters X).K.K)) (railLegC 𝐀𝐕 𝐀𝐚 m) := by
  obtain ⟨Ecu, hE, hv⟩ := kitIsland_expandsTo_cu X B V tbl s hpr hpl htbl
  refine ⟨Ecu, hE, ?_⟩
  have h := unitValue_of_law Ecu hv (fun _ => (1 : (routeLetters X).K.K)) (fun z x z' c x' => by
    rw [(𝕋).enlargedUnitLaw s z x z' c x', ReplayTable.alphabet_copy]
    simp [AllEqual])
  exact h

end KitBV

end SymPlGH.Paper.Section14Record
