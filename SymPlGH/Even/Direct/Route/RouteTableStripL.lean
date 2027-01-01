module

public import SymPlGH.Even.Direct.Route.RouteTableTransportL
public import SymPlGH.Even.Direct.Lifted.LiftedTableStrip
public import SymPlGH.Even.Direct.Route.RouteIslandForced
public import SymPlGH.Even.Direct.Route.RouteIslandAdapter
public import SymPlGH.Even.Direct.RouteStrip.RouteStripLetters
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises
public import SymPlGH.Even.Direct.LetterFitNodes
public import SymPlGH.Even.Direct.KeyRunLifts
public import SymPlGH.Even.Direct.Elim.ElimTyping
public import SymPlGH.Even.Direct.Elim.ElimSlots
public import SymPlGH.Even.Direct.TD.TDMemberReadingTD
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The strips of the owners of the route flow at their lifts

Lemmas 14.34 and 14.37, read at the typed datum of the route (Lemma 14.24).

A strip of an island core of an owner of the respelled terminal state of the route has as entry the read gate of the
far word of its target on the leg port of its shore (`coreAt_sl_readFold`), its source; its target segments are the
far segments, the source and the dual of the far segments, all of one letter (`RouteTableShape`). With the laws of
the typed gate family its typed image at a right lift is the read gate of the typed far word on the typed gate family
(`TypedGateLaws.sigma_typedImage_readFold`). Its value, the far segments under their members followed by the dual
segments under theirs (`stripLetterVal`), is read by the typed oracle at the lifts of its reader slots, one run from
the left lift of its target, where the members read it (`den_typedSelL_eq_den`); it has the far letters and their
duals reversed as letters, it is on the diagonal when the members of the dual segments mirror those of the far
segments (`MemberReading.turnDiag_den_strip`), and the target reads the far letters and their duals where the value
does, its source being on the rails, which do not move the lifts. So the strips of the owners flow at their lifts
(`routeStrip_flowL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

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
  (I : (routeTL X).CouponImage (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)))
  (hI : I.coupon = routeTypedCoupon (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
    (routeTypedCouponsOf X (routeTyping X)))
  {hreaders : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = (routeRd X).readerCount a}
  (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter) (loT : Letter → Fin (routeTDatum X).letters)
  {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
  {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
  {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
  (hτ : SlotTwist (routeTL X) A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (D₀ : DecoReading (routeRd X)) (untyped : Fin (routeTDatum X).letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = (routeTDatum X).readerCount a)
  (κ : ℕ → Equiv.Perm (ClassVariant D DL DR C)) (st : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (routeRd
      X).letters)
  {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (hr : ∀ a, (routeTDatum X).readerCount a ≤ d)
  (inProgram outP : CExpr (routeRd X).signature → Equiv.Perm (ClassVariant D DL DR C))
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeRd X).signature.coupons → (routeTDatum X).Perms →
    TSel (routeRd X).readerCount → TSel (routeRd X).readerCount)
  (carries : Fin (routeRd X).signature.coupons → Bool) (sm : Fin (routeRd X).letters → Bool)
  (ev : AccTerm → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (hpos : ∀ a, 0 < (routeRd X).readerCount a) (hposT : ∀ a, 0 < (routeTDatum X).readerCount a)

open scoped Notation.𝒲 Notation.calP Notation.𝓡𝓐 Notation.𝓢 Notation.𝓒 Notation.𝓜_𝓡_etc Notation.𝒸𝓌 Notation.𝒸𝓋 Notation.𝓣𝓥
  Notation.𝔩𝔦𝔫𝔢_𝔩₀_etc Notation.𝓷_𝔚_etc Notation.𝔪_𝔩𝔬

/-- **A strip of an owner of the route flows at its lift** (Lemmas 14.24, 14.34 and 14.37): at a
strip coupon of an island
core of an owner of the respelled terminal state, under the laws of the typed
gate family of the strips, with the creators of its target, the members of the dual segments of the target mirroring
those of its far segments and every segment of the target typed under its member from the left lift of the target, the
rails being summed, the turn coordinates of the tables their reader slots and the output permutations those of the
words. -/
theorem routeStrip_flowL {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (ITD : TDInputs (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped 𝒫 κ st) (hDL : (𝓡).DualLaw)
    (hU : ∀ l u w (e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (w.map (routeEx X).letterOf)),
      (routeEx X).table l u w = some e → Expr.Untwisted (routeTL X).σ e)
    (hco : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      𝓣𝓒 (I.coupon ρ k) g ((routeTL X).selWord (routeRd X).readerCount hreaders tu
        (leftLift (routeTL X).σ ((routeRd X).signature.input k) ρ)) =
      (routeTL X).selWord (routeRd X).readerCount hreaders (couponOutL ρ k g tu)
        (leftLift (routeTL X).σ ((routeRd X).signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (routeRd X).signature.output k)
    (hout : ∀ c, outP c = wordPerm (routeTL X).σ (outLettersC (routeEx X) 𝒲 c))
    (hwp : ∀ l (s t : ℕ × Bool) (e : OExpr (routeRd X).signature ((portWordAt 𝒲 s).map (routeEx X).letterOf)
      ((portWordAt 𝒲 t).map (routeEx X).letterOf)), (routeEx X).table l (portWordAt 𝒲 s) (portWordAt 𝒲 t) = some e →
      wp (.table l s t) = readSlots e)
    {lineT : Fin (routeTDatum X).letters → Bool}
    (gl : TypedGateLaws (R₀ := routeRd X) (routeTL X) (fun P => P ∈ 𝔩𝔢𝔤𝔰) (coreGood (routeTable X (routeTyping X)))
      lineT 𝔣 𝔡 (portNext (routeRd X) 𝔩𝔦𝔫𝔢 𝔩₀ 𝔩𝔢𝔤𝔰) 𝔤𝔞𝔱𝔢)
    (hrs : ∀ x, routeRail X x = true → sm ((routeEx X).letterOf x) = true)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {recipe : Recipe} (hrc : v.1 = .inr recipe)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (l s t offW offV : ℕ) (ms : List AccTerm) {b : Bool}
    (htl : l ≠ (routeTable X (routeTyping X)).transportLabel)
    (hk : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.sl b))
    (hmem : (l, s, t) ∈ recipeTriples recipe) (hL : (routeTableSide X).NT.listOne l = true)
    (hC : CreatorsAt (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 𝓜 (𝒸𝓌 v) (𝒸𝓋 v) (.coupon l s t) offW offV)
    (hmir : ∀ j < 𝓷, ev (((𝓢 (𝓡𝓐 t)).map 𝓜).getD (𝓷 + (𝓢 (𝓡𝓐 s)).length + (𝓷 - 1 - j)) .one) =
      ev (((𝓢 (𝓡𝓐 t)).map 𝓜).getD j .one))
    (hty : ∀ i < (𝓢 (𝓡𝓐 t)).length, SegTyped (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫
      (segPairs (𝓢 (𝓡𝓐 t))) (leftLift (routeTL X).σ (((𝒲).word (𝓡𝓐 t)).map (routeEx X).letterOf) ρ) i
      (ev (((𝓢 (𝓡𝓐 t)).map 𝓜).getD i .one)).right) :
    (𝓕 v) ρ (.coupon l s t) offW offV ms := by
  obtain ⟨ℓ₀T, -⟩ : ∃ x : Fin (routeTDatum X).letters, x = (routeTL X).lo 1 𝔩₀ := ⟨_, rfl⟩
  intro l' s' t' heq _
  injection heq with e1 e2 e3
  subst e1 e2 e3
  obtain ⟨hs, ht⟩ := recipeTriples_addresses recipe _ hmem
  have h1 : portWordAt 𝒲 (𝓡𝓐 s, false) = (respellState p).1.1.word s := routeDeco_word X hv hrc hs
  have h2 : portWordAt 𝒲 (𝓡𝓐 t, false) = (respellState p).1.1.word t := routeDeco_word X hv hrc ht
  have hex : ∃ e, (routeEx X).table l (portWordAt 𝒲 (𝓡𝓐 s, false)) (portWordAt 𝒲 (𝓡𝓐 t, false)) = some e := by
    rw [h1, h2]
    exact routeTableSide_entries_respell X hT hprobes typed v hv recipe hrc _ hmem hL
  obtain ⟨e, he⟩ := hex
  -- the segments of the strip
  have laws' := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨hW, -, -⟩ := laws'.owners v hv recipe hrc
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hshape := routeOwnerTables_shape X hT hprobes typed hlabels hLC v hv recipe hrc _ hmem hL
  obtain ⟨⟨σs, hσs₀⟩, -, -⟩ := hshape.strip htl b hk
  have hσs : 𝓢 (𝓡𝓐 t) = σs ++ (𝓢 (𝓡𝓐 s) ++ dualSegs σs) := hσs₀
  have hlen1 : ∀ σ ∈ 𝓢 (𝓡𝓐 s) ++ 𝓢 (𝓡𝓐 t), (𝒫).len σ.1 = 1 := by
    intro σ hσ
    have h := hshape.segOne σ hσ
    unfold segWidth at h
    rw [← h, ← hws, List.length_map]
    rfl
  have hone : ∀ σ ∈ σs ++ (𝓢 (𝓡𝓐 s) ++ dualSegs σs), (𝒫).len σ.1 = 1 :=
    fun σ hσ => hlen1 σ (List.mem_append_right _ (hσs ▸ hσ))
  have hσ1 : ∀ σ ∈ σs, (𝒫).len σ.1 = 1 := fun σ hσ => hone σ (List.mem_append_left _ hσ)
  have hs1 : ∀ σ ∈ 𝓢 (𝓡𝓐 s), (𝒫).len σ.1 = 1 := fun σ hσ => hlen1 σ (List.mem_append_left _ hσ)
  have hPs : segDecoWord 𝒫 (𝓢 (𝓡𝓐 s)) = (𝒫).word (𝓡𝓐 s) := wordsOK_atom recipe hW s hs
  have hPt : segDecoWord 𝒫 (𝓢 (𝓡𝓐 t)) = (𝒫).word (𝓡𝓐 t) := wordsOK_atom recipe hW t ht
  have hlt : (𝓢 (𝓡𝓐 t)).length = σs.length + ((𝓢 (𝓡𝓐 s)).length + σs.length) := by
    rw [hσs]; simp [dualSegs]
  have hn : 𝓷 = σs.length := by omega
  have htake : (𝓢 (𝓡𝓐 t)).take σs.length = σs := by rw [hσs, List.take_left' rfl]
  -- the entry: the read gate of the far word on the leg port
  have hte : (routeTableSide X).table l (portWordAt 𝒲 (𝓡𝓐 s, false)) (portWordAt 𝒲 (𝓡𝓐 t, false)) = some e := he
  rw [routeTableSide_table] at hte
  have hold := routeCoreTable_strip_old _ _ _ _ _ _ _ _ (by simp [coreStripL, hk]) hte
  rw [RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at hte
  obtain ⟨hus, hv0, he0⟩ := coreAt_sl_readFold _ _ _ hte
  have hgood : ∀ a ∈ (RouteCoupons.farWordOf (portWordAt 𝒲 (𝓡𝓐 t, false))).map
      (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)),
      coreGood (routeTable X (routeTyping X)) a := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    show (untypedLetter ((routeDatumAt X (routeTyping X)).lo y)).1 ∈ (routeTable X (routeTyping X)).oldLetters
    rw [untypedLetter_lo (routeDatumAt X (routeTyping X)) (routeNames_old X (routeTyping X) _ (hold y hy))]
    exact hold y hy
  have hQ : (portWordAt 𝒲 (𝓡𝓐 s, false)).map
      (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) ∈
        𝔩𝔢𝔤𝔰 := by
    rw [hus]
    exact legW_mem_legPorts _ _ _ _ b
  have hgR : ∀ a Q, readSlots (𝔤𝔞𝔱𝔢 a Q) = [] := fun a Q =>
    readSlots_of_forcedBy _ (forcedBy_stripGate (good := fun _ => True) (fun _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) a Q)
  have hinner : innerPort (portNext (routeRd X) 𝔩𝔦𝔫𝔢 𝔩₀ 𝔩𝔢𝔤𝔰) 𝔚 𝔔 = 𝔔 := innerPort_of_leg (routeTL X) gl 𝔚 𝔔 hQ
  have hsig : (⟨_, _, LiftedLetters.typedImage I ρ e (hU _ _ _ e he)⟩ : Σ a b, OExpr (routeTDatum X).signature a b) =
      ⟨_, _, readFold (farOf lineT ℓ₀T) (dualOf (routeTDatum X) lineT ℓ₀T)
        (typedNext (routeTL X) (fun P => P ∈ 𝔩𝔢𝔤𝔰) (coreGood (routeTable X (routeTyping X))) lineT ℓ₀T)
        (typedGate (routeTL X) _ _ lineT ℓ₀T _ _ _ _ gl I) ((routeTL X).word 𝔚 ρ) ((routeTL X).word 𝔔 ρ)⟩ := by
    subst he0
    exact (congrArg (fun x => (⟨_, _, x⟩ : Σ a b, OExpr (routeTDatum X).signature a b))
      (typedImage_castTarget I ρ hv0 _ _)).trans ((sigma_castTarget _ _).trans
        (gl.sigma_typedImage_readFold (ℓ₀T := ℓ₀T) I hgood hQ ρ ((untwisted_castTarget hv0 _).mp (hU _ _ _ _ he))))
  have hRL : Expr.readLetters e = 𝔚 ++ ((𝔚).map (𝔡)).reverse := by
    rw [he0]
    exact (readLetters_castTargetR _ _).trans (readLetters_readFold_good (routeTL X) gl hgR hgood 𝔔)
  -- the letters of the target
  have hPw : ∀ a, ((𝒫).word a).map Prod.fst = portWordAt 𝒲 (a, false) := fun a => hws a
  have hLs : ((segDecoWord 𝒫 (𝓢 (𝓡𝓐 s))).map Prod.fst).map (routeEx X).letterOf = 𝔔 := by
    rw [hPs, hPw]
    rfl
  have hLt : ((segDecoWord 𝒫 (𝓢 (𝓡𝓐 t))).map Prod.fst).map (routeEx X).letterOf =
      (portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf := by
    rw [hPt, hPw]
  have hvT : (portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf =
      (𝔚).map (𝔣) ++ (𝔔 ++ ((𝔚).map (𝔡)).reverse) := by
    rw [← hinner]
    exact hv0.symm
  have hlenσ : (((segDecoWord 𝒫 σs).map Prod.fst).map (routeEx X).letterOf).length = σs.length := by
    rw [List.length_map, List.length_map, length_segDecoWord_of_single hσ1]
  have hlenS : (𝓢 (𝓡𝓐 s)).length = (𝔔).length := by
    rw [← hLs, List.length_map, List.length_map, length_segDecoWord_of_single hs1]
  have hlenT : (𝓢 (𝓡𝓐 t)).length = (portWordAt 𝒲 (𝓡𝓐 t, false)).length := by
    rw [← List.length_map (f := (routeEx X).letterOf), ← hLt, List.length_map, List.length_map, hσs,
      length_segDecoWord_of_single hone]
  have hWl : (𝔚).length = σs.length := by
    have h := congrArg List.length hvT
    simp only [List.length_map, List.length_append, List.length_reverse] at h hlenS ⊢
    omega
  have hsplit : ((segDecoWord 𝒫 (𝓢 (𝓡𝓐 t))).map Prod.fst).map (routeEx X).letterOf =
      ((segDecoWord 𝒫 σs).map Prod.fst).map (routeEx X).letterOf ++
        (((segDecoWord 𝒫 (𝓢 (𝓡𝓐 s))).map Prod.fst).map (routeEx X).letterOf ++
          ((segDecoWord 𝒫 (dualSegs σs)).map Prod.fst).map (routeEx X).letterOf) := by
    rw [hσs, segDecoWord_append, segDecoWord_append]
    simp only [List.map_append]
  rw [hsplit, hvT, hLs] at hLt
  obtain ⟨hLσ, hLd⟩ := List.append_inj hLt (by rw [hlenσ, List.length_map, hWl])
  have hLd' := List.append_cancel_left hLd
  rw [gl.map_far_good hgood] at hLσ
  -- the value
  have hmo : (𝒸𝓌 v) (offW + inWords (routeTableSide X).NT 𝒲 l (𝓡𝓐 s) (𝓡𝓐 t)) = 𝔪 :=
    cw_coupon_of_creatorsAt 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _ hL hC
  have hval : (𝓣𝓥 v) l (𝓡𝓐 s) (𝓡𝓐 t) ms ((𝒸𝓌 v) (offW + inWords (routeTableSide X).NT 𝒲 l (𝓡𝓐 s) (𝓡𝓐 t))) =
      some 𝔳 := by
    rw [routeTabVOf_sl (R := routeRd X) hpos (routeEx X) _ _ _ _ _ _ (respellState p) v htl hk, hmo]
    show some (DecoSel.cat (segSel ((𝓢 (𝓡𝓐 t)).take 𝓷) ((𝔪).take 𝓷))
      (segSel (dualSegs ((𝓢 (𝓡𝓐 t)).take 𝓷)) ((𝔪).drop (𝓷 + (𝓢 (𝓡𝓐 s)).length)))) = _
    rw [hn, htake]
  have hlF : ((𝔪).take σs.length).length = σs.length := by rw [List.length_take, List.length_map]; omega
  have hlD : ((𝔪).drop (σs.length + (𝓢 (𝓡𝓐 s)).length)).length = (dualSegs σs).length := by
    rw [List.length_drop, List.length_map]; simp only [dualSegs, List.length_reverse, List.length_map]; omega
  have hdsl : decoSelLetters (routeEx X).letterOf 𝒫 𝔳 = Expr.readLetters e := by
    show decoSelLetters (routeEx X).letterOf 𝒫 (segSel (R := routeRd X) σs ((𝔪).take σs.length)) ++
      decoSelLetters (routeEx X).letterOf 𝒫 (segSel (R := routeRd X) (dualSegs σs)
        ((𝔪).drop (σs.length + (𝓢 (𝓡𝓐 s)).length))) = _
    rw [decoSelLetters_segSel _ _ _ _ hlF.symm, decoSelLetters_segSel _ _ _ _ hlD.symm, hRL, ← hLd', ← hLσ]
    simp only [List.map_map]
    rfl
  have hRun : ReadsInRunAt (routeTL X) e :=
    (routeTable_lifts X he).1 (routeStripL_leaf X l (decide_eq_true ⟨b, hk⟩))
  have hE : CExpr.expandVars (routeEx X) 𝒲 (.table l (𝓡𝓐 s, false) (𝓡𝓐 t, false)) = some (⟨_, _, e⟩, []) := by
    simp only [CExpr.expandVars, he, Option.map_some]
  have hls : nodeSlotLifts (routeTL X) (routeEx X) 𝒲 wp ρ (.table l (𝓡𝓐 s, false) (𝓡𝓐 t, false)) =
      runLifts 𝔩𝔬 ((Expr.readLetters e).map (routeTL X).σ) := by
    rw [nodeSlotLifts_eq_readLifts hE (hwp _ _ _ e he), hRun ρ]
  have hrun : ∀ k < (decoSelLetters (routeEx X).letterOf 𝒫 𝔳).length,
      (runLifts 𝔩𝔬 ((Expr.readLetters e).map (routeTL X).σ)).getD k 1 =
        wordPerm (routeTL X).σ ((decoSelLetters (routeEx X).letterOf 𝒫 𝔳).take k) * 𝔩𝔬 := by
    intro k hk
    rw [hdsl] at hk ⊢
    exact getD_runLifts _ _ _ hk
  have hSperm : wordPerm (routeTL X).σ (segsLetters (routeEx X).letterOf 𝒫 (segPairs (𝓢 (𝓡𝓐 s)))) = 1 := by
    rw [segsLetters_segPairsW, hLs]
    exact gl.perm_leg _ hQ
  have htyLM : TypedSelLM hτ st pv 𝒫 (lo := (routeEx X).letterOf) ((𝔳).map ev)
      (runLifts 𝔩𝔬 ((Expr.readLetters e).map (routeTL X).σ)) := by
    rw [typedSelLM_iff_typedSelLH hτ st pv 𝒫 ev]
    refine typedSelLH_of_typedSelH (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫 _ 𝔩𝔬 _ ?_ ?_
    · intro k hk
      rw [decoSelLetters_map] at hk ⊢
      exact hrun k hk
    · show TypedSelH (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫
        (DecoSel.cat ((segSel (R := routeRd X) σs ((𝔪).take σs.length)).map fun a => (ev a).right)
          ((segSel (R := routeRd X) (dualSegs σs) ((𝔪).drop (σs.length + (𝓢 (𝓡𝓐 s)).length))).map
            fun a => (ev a).right)) 𝔩𝔬
      rw [segSel_map, segSel_map, List.map_take, List.map_drop]
      refine typedSelH_strip (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫
        ((𝔪).map fun a => (ev a).right) (by rw [List.length_map, List.length_map, hσs]) hSperm 𝔩𝔬 fun i hi => ?_
      have hi' : i < (𝓢 (𝓡𝓐 t)).length := by simpa using hi
      have h := hty i hi'
      rw [show segPairs (𝓢 (𝓡𝓐 t)) = segPairs (σs ++ (𝓢 (𝓡𝓐 s) ++ dualSegs σs)) from congrArg segPairs hσs] at h
      rw [List.getD_eq_getElem _ _ hi, List.getElem_map, ← List.getD_eq_getElem _ AccTerm.one (by simpa using hi)]
      exact h
  have hV : (𝓦) ρ (.table l (𝓡𝓐 s, false) (𝓡𝓐 t, false)) ((𝔳).map ev) = (𝓡).den 𝒫 𝔩𝔬 ((𝔳).map ev) := by
    show DecoSel.den (typedDecoProgram (routeTL X) (routeEx X).letterOf tl 𝒫)
      (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ)
      (typedSelL (routeTL X) (routeEx X).letterOf hreaders 𝒫 (((𝔳).map ev).map fun x => x.left)
        (nodeSlotLifts (routeTL X) (routeEx X) 𝒲 wp ρ (.table l (𝓡𝓐 s, false) (𝓡𝓐 t, false)))) = _
    rw [hls]
    refine den_typedSelL_eq_den (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ st ITD _ _ _
      ?_ htyLM ?_
    · show EvenProg.NoDupRef ((segSel (R := routeRd X) σs ((𝔪).take σs.length)).map ev) ∧
        EvenProg.NoDupRef ((segSel (R := routeRd X) (dualSegs σs) ((𝔪).drop (σs.length + (𝓢 (𝓡𝓐 s)).length))).map ev)
      rw [segSel_map, segSel_map]
      exact ⟨noDupRef_segSel _ _, noDupRef_segSel _ _⟩
    · intro k hk
      rw [decoSelLetters_map] at hk ⊢
      exact hrun k hk
  have htv : tableValL 𝒲 (routeTableSide X).NT 𝓡𝓐 (𝒸𝓌 v) (𝓣𝓥 v) 𝓡 𝓦 ev ρ l s t offW ms =
      (𝓡).den 𝒫 𝔩𝔬 ((𝔳).map ev) := by
    unfold tableValL
    erw [hval]
    exact hV
  -- the letters of the value
  have hl0 : 𝔩𝔬 = ρ := by
    show leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ = ρ
    rw [show (portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf = _ from hv0.symm]
    exact leftLift_readFoldOut (routeTL X) gl hgood hQ ρ
  have hterm : (𝓡).termLetters 𝒫 ((segSel (R := routeRd X) σs ((𝔪).take σs.length)).map ev) =
      ((segDecoWord 𝒫 σs).map Prod.fst).map (routeEx X).letterOf := by
    rw [segSel_map]
    exact MemberReading.termLetters_segSel _ _ _ _ (by rw [List.length_map, hlF])
  have hzl : SelWord.letters ((𝓡).den 𝒫 𝔩𝔬 ((𝔳).map ev)) =
      ((routeTL X).word 𝔚 ρ).map (farOf lineT ℓ₀T) ++
        (((routeTL X).word 𝔚 ρ).map (dualOf (routeTDatum X) lineT ℓ₀T)).reverse := by
    have e1 := letters_den_rdTD (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ ITD.lo_tl 𝔩𝔬 σs
      _ ev hlF.symm
    have e2 := letters_den_rdTD (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ ITD.lo_tl
      ((𝓡).after 𝔩𝔬 ((𝓡).termLetters 𝒫 ((segSel (R := routeRd X) σs ((𝔪).take σs.length)).map ev)))
      (dualSegs σs) _ ev hlD.symm
    have e3 : ((𝓡).after 𝔩𝔬 ((𝓡).termLetters 𝒫 ((segSel (R := routeRd X) σs ((𝔪).take σs.length)).map ev)) :
        Equiv.Perm (ClassVariant D DL DR C)) =
        wordPerm (routeTL X).σ (((segDecoWord 𝒫 σs).map Prod.fst).map (routeEx X).letterOf) * 𝔩𝔬 := by
      rw [hterm]
      exact after_rdTD (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ _ _
    calc SelWord.letters ((𝓡).den 𝒫 𝔩𝔬 ((𝔳).map ev))
        = SelWord.letters ((𝓡).den 𝒫 𝔩𝔬 ((segSel (R := routeRd X) σs ((𝔪).take σs.length)).map ev)) ++
          SelWord.letters ((𝓡).den 𝒫 ((𝓡).after 𝔩𝔬 ((𝓡).termLetters 𝒫
            ((segSel (R := routeRd X) σs ((𝔪).take σs.length)).map ev)))
            ((segSel (R := routeRd X) (dualSegs σs) ((𝔪).drop (σs.length + (𝓢 (𝓡𝓐 s)).length))).map ev)) :=
          SelWord.letters_append _ _
      _ = (routeTL X).word (((segDecoWord 𝒫 σs).map Prod.fst).map (routeEx X).letterOf) 𝔩𝔬 ++
          (routeTL X).word (((segDecoWord 𝒫 (dualSegs σs)).map Prod.fst).map (routeEx X).letterOf)
            ((𝓡).after 𝔩𝔬 ((𝓡).termLetters 𝒫 ((segSel (R := routeRd X) σs ((𝔪).take σs.length)).map ev))) := by
          rw [e1, e2]
      _ = _ := by
          rw [e3, hLσ, hLd', hl0, gl.word_dualRev 𝔚 hgood ρ, gl.map_farOf_word 𝔚 hgood ρ]
  have hzt : ((𝓡).den 𝒫 𝔩𝔬 ((𝔳).map ev)).map (fun x => x.2.val) =
      (selTurns hr ((𝓡).den 𝒫 𝔩𝔬 ((𝔳).map ev))).map Fin.val := by
    simp [selTurns, Function.comp_def]
  have hS : (𝓡).StepDual := stepDual_tdMemberReading (routeTL X) (routeEx X).letterOf tl hreaders _ hτ.act hτ.mul pv
    ITD.mate
  have hdiag : TurnDiag ((routeTL X).word 𝔚 ρ).length
      (fun k => ((selTurns hr ((𝓡).den 𝒫 𝔩𝔬 ((𝔳).map ev))).map Fin.val).getD k 0) := by
    rw [← hzt, LiftedLetters.length_word, hWl]
    have e : (fun k => (((𝓡).den 𝒫 𝔩𝔬 ((𝔳).map ev)).map fun x => x.2.val).getD k 0) =
        (routeTDatum X).posOf ((𝓡).den 𝒫 𝔩𝔬 ((𝔳).map ev)) := by
      funext k
      simp [RecordDatum.posOf, List.getD_eq_getElem?_getD]
    rw [e]
    refine MemberReading.turnDiag_den_strip (𝓡) hDL hS 𝒫 ev 𝔩𝔬 hσ1 _ _ hlF
      (by rw [hlD]; simp [dualSegs]) fun j hj => ?_
    have hm := hmir j (by rw [hn]; exact hj)
    rw [hn] at hm
    have d1 : ((𝔪).drop (σs.length + (𝓢 (𝓡𝓐 s)).length)).getD (σs.length - 1 - j) .one =
        (𝔪).getD (σs.length + (𝓢 (𝓡𝓐 s)).length + (σs.length - 1 - j)) .one := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    have d2 : ((𝔪).take σs.length).getD j .one = (𝔪).getD j .one := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD]
    exact (congrArg ev d1).trans (hm.trans (congrArg ev d2).symm)
  -- the target
  have hpl : ∀ q : ℕ × Bool, (permLift (outP (.identity q)) (permLift (rowPermL outP id []) ρ) :
      Equiv.Perm (ClassVariant D DL DR C)) =
      leftLift (routeTL X).σ ((portWordAt 𝒲 q).map (routeEx X).letterOf) ρ := by
    intro q
    rw [hout]
    simp [permLift, rowPermL, leftLift, outLettersC]
  have hBw : sideDenL 𝓡 𝒫 outP (fun (lam : Equiv.Perm (ClassVariant D DL DR C)) q =>
      (permLift (outP (.identity q)) lam : Equiv.Perm (ClassVariant D DL DR C))) 𝓢 ρ
      (tgtPorts 𝓡𝓐 (.coupon l s t))
      (memOut (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (.coupon l s t) offW offV ms) ev =
      (𝓡).den 𝒫 𝔩𝔬 ((segSel (R := routeRd X) (σs ++ (𝓢 (𝓡𝓐 s) ++ dualSegs σs)) 𝔪).map ev) := by
    simp only [tgtPorts, sideDenL, memOut, hL, List.append_nil, portSegsAt, id, Bool.false_eq_true,
      ↓reduceIte]
    rw [hmo, hpl, List.take_of_length_le (by simp)]
    exact congrArg (fun L => (𝓡).den 𝒫 𝔩𝔬 ((segSel (R := routeRd X) L 𝔪).map ev)) hσs
  have hlm : (σs ++ (𝓢 (𝓡𝓐 s) ++ dualSegs σs)).length = (𝔪).length := by rw [List.length_map, hσs]
  have hrail : ∀ x ∈ portWordAt 𝒲 (𝓡𝓐 s, false), routeRail X x = true := by
    intro x hx
    rw [hus] at hx
    simp only [enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simpa [routeRail] using routeRail_strand X (routeTyping X) b
  have hsrcL : sideLetters (routeEx X) 𝒲 (srcPorts 𝓡𝓐 (.coupon l s t)) =
      (portWordAt 𝒲 (𝓡𝓐 s, false)).map (routeEx X).letterOf := by simp [sideLetters, srcPorts]
  have htgtL : sideLetters (routeEx X) 𝒲 (tgtPorts 𝓡𝓐 (.coupon l s t)) =
      (portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf := by simp [sideLetters, tgtPorts]
  have hlenV : (portWordAt 𝒲 (𝓡𝓐 t, false)).length = σs.length + ((𝓢 (𝓡𝓐 s)).length + σs.length) := by
    rw [← hlenT, hlt]
  erw [htv, hsrcL, htgtL]
  refine flowAtL_liftTab_readFold (routeTL X) I (routeTD_laws X (routeTyping X)) hreaders act code (routeEx X) 𝒲
    (fun _ => false) 𝓣𝓒 𝓣𝓚 couponOutL letterCup carries inProgram outP sm hco couponLettersL
    (typedCouponOut_letters (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) hposT) (farOf lineT ℓ₀T) (dualOf (routeTDatum X) lineT ℓ₀T)
    (typedNext (routeTL X) _ _ lineT ℓ₀T) (typedGate (routeTL X) _ _ lineT ℓ₀T _ _ _ _ gl I)
    (readSlots_typedGate gl I hgR) l _ _ rfl he (hU _ _ _ e he) ρ [] _ _ _ _ _ hsig _ hzl hzt hdiag ?_ ?_ ?_ ?_
  · erw [hBw]
    rw [(𝓡).length_den_segSel_reading 𝒫 𝔩𝔬 _ _ ev hlm, length_segDecoWord_of_single hone, ← hσs, hlenT]
  · intro k a hk1 hk2 hka
    rw [LiftedLetters.length_word, hWl] at hk1 hk2
    rw [hvT] at hka
    have hk3 : k - σs.length < (𝔔).length := by
      rw [← hlenS]
      rw [hlenV] at hk2
      omega
    rw [List.getElem?_append_right (by rw [List.length_map, hWl]; exact hk1), List.length_map, hWl,
      List.getElem?_append_left hk3] at hka
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hka)
    exact hrs x (hrail x hx)
  · intro k a hk _ _
    rw [LiftedLetters.length_word, hWl] at hk
    erw [hBw]
    exact MemberReading.posOf_den_strip_far (𝓡) 𝒫 ev 𝔩𝔬 hone 𝔪 hlm hk
  · intro k a hk _ _
    rw [LiftedLetters.length_word, hWl] at hk ⊢
    erw [hBw]
    have hidx : (portWordAt 𝒲 (𝓡𝓐 t, false)).length - σs.length + k = σs.length + (𝓢 (𝓡𝓐 s)).length + k := by
      rw [hlenV]; omega
    simp only [hidx]
    refine MemberReading.posOf_den_strip_dual (𝓡) 𝒫 ev 𝔩𝔬 hone 𝔪 hlm (fun l' => ?_) hk
    have e := after_rdTD (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ
      (((segDecoWord 𝒫 (𝓢 (𝓡𝓐 s))).map Prod.fst).map (routeEx X).letterOf) l'
    have hp : wordPerm (routeTL X).σ (((segDecoWord 𝒫 (𝓢 (𝓡𝓐 s))).map Prod.fst).map (routeEx X).letterOf) = 1 := by
      rw [hLs]; exact gl.perm_leg _ hQ
    rw [hp] at e
    exact e.trans (one_mul (M := Equiv.Perm (ClassVariant D DL DR C)) l')

/-- **The laws of the typed gate family of the strips of the route** (Lemmas 14.24 and 14.37), the
gate laws of the island data of the route (`routeIslandC`): the gates of the enlarged strips with the old letters as
good letters, at the lines of a Morita datum of the typed datum passed by the typed old letters. -/
theorem routeStrip_gateLaws {laws : (routeTDatum X).Laws} (M : MoritaLines (routeTDatum X) laws)
    (hlineOld : ∀ l (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)),
      coreGood (routeTable X (routeTyping X)) a → lineTest M ((routeTL X).lo l a) = true) :
    TypedGateLaws (R₀ := routeRd X) (routeTL X) (fun P => P ∈ 𝔩𝔢𝔤𝔰) (coreGood (routeTable X (routeTyping X)))
      (lineTest M) 𝔣 𝔡 (portNext (routeRd X) 𝔩𝔦𝔫𝔢 𝔩₀ 𝔩𝔢𝔤𝔰) 𝔤𝔞𝔱𝔢 :=
  routeGateLaws (routeNames_nodup X (routeTyping X)) (routeRotIdx X (routeTyping X)) (route_rot_in X (routeTyping X))
    (route_rot_out X (routeTyping X)) 𝔩𝔦𝔫𝔢 𝔩₀ M (fun sh => (routeStrand_names X (routeTyping X) sh).1)
    (routeLine_old X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
    (fun sh => tablePerm_of_not_old X (routeStrand_names X (routeTyping X) sh).2 true) hlineOld

end Route

end SymPlGH.Record.Direct
