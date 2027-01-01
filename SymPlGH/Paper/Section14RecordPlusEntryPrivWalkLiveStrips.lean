module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSIsland
public import SymPlGH.Even.Direct.Lifted.LiftedTableStrip
public import SymPlGH.Even.Direct.Table.TableFlowKinds
public import SymPlGH.Even.Direct.RouteStrip.RouteStripLetters

/-!
# The strips of the private expression carry their turn slots (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

The labels of an expression are read off as a selected word of its reader letters (`readSelW`, `letters_readSelW`,
`vals_readSelW`). An entry whose typed image at a right lift is a read gate of a word of `m` letters with no reader in
its gates outputs, at the labels read from its slots, the slot `i` at its letter `i` and the slot `m + j` at its letter
`m + k + j`, `k` the length of the inner port (`outSelL_pos_readFold`): a read gate outputs the selected words read by
its readers of the far word and of the reversed dual word around its inner port. At the kit the strips of the island
cores are such entries (`plusIslandTableI_stripEntry`, `TypedGateLaws.sigma_typedImage_readFold`), so a strip table of
the private expression carries its turn slots at the far letters and their duals of its target (`privStripTurns`,
`privTablePassL_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The labels at the readers as a selected word -/

section ReadSel

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The selected word read by the readers** of an expression at a labelling: every reader letter with its label. -/
def readSelW : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    SelWord R
  | _, _, .coupon _, _ => []
  | _, _, .id _, _ => []
  | _, _, .read a, ℓ => [⟨a, ℓ.2⟩]
  | _, _, .comp f g, ℓ => readSelW f ℓ.2.1 ++ readSelW g ℓ.2.2
  | _, _, .tensor f g, ℓ => readSelW f ℓ.2.1 ++ readSelW g ℓ.2.2

theorem letters_readSelW : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e), SelWord.letters (readSelW e ℓ) = Expr.readLetters e
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp f g, ℓ => by
      simp only [readSelW, SelWord.letters, List.map_append] at *
      rw [← SelWord.letters, ← SelWord.letters, letters_readSelW f, letters_readSelW g]
      rfl
  | _, _, .tensor f g, ℓ => by
      simp only [readSelW, SelWord.letters, List.map_append] at *
      rw [← SelWord.letters, ← SelWord.letters, letters_readSelW f, letters_readSelW g]
      rfl

theorem vals_readSelW : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e), (readSelW e ℓ).map (fun x => x.2.val) = readVals e ℓ
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp f g, ℓ => by
      simp only [readSelW, readVals, List.map_append, vals_readSelW f, vals_readSelW g]
  | _, _, .tensor f g, ℓ => by
      simp only [readSelW, readVals, List.map_append, vals_readSelW f, vals_readSelW g]

theorem posOf_readSelW {u v : List (Fin R.letters)} (e : OExpr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) {d : ℕ} {τ : List (Fin d)} (hv : readVals e ℓ = τ.map Fin.val) (k : ℕ) :
    R.posOf (readSelW e ℓ) k = slotVal τ k := by
  have h := congrArg (fun l : List ℕ => l[k]?) ((vals_readSelW e ℓ).trans hv)
  simp only [List.getElem?_map] at h
  unfold RecordDatum.posOf slotVal
  rw [h]

end ReadSel

/-! ## The output of an entry whose typed image is a read gate -/

section ReadFold

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
      T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
  (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
  (couponLettersT : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOutT k g su).letters = RT.signature.output k)

theorem posOf_append_lt {R : RecordDatum L} (a b : SelWord R) {k : ℕ} (hk : k < a.length) :
    R.posOf (a ++ b) k = R.posOf a k := by
  unfold RecordDatum.posOf
  rw [List.getElem?_append_left hk]

theorem posOf_append_add {R : RecordDatum L} (a b : SelWord R) (k : ℕ) :
    R.posOf (a ++ b) (a.length + k) = R.posOf b k := by
  unfold RecordDatum.posOf
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

include hco couponLettersL couponLettersT in
/-- **The output of an entry whose typed image is a read gate, at the labels read from its slots**: the slots of the far letters at the far letters of the output, the slots of the dual letters at the dual letters
after the inner port. -/
theorem outSelL_pos_readFold (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (hU : Expr.Untwisted T.σ e) {far dualL : Fin RT.letters → Fin RT.letters}
    {nextPort : Fin RT.letters → List (Fin RT.letters) → List (Fin RT.letters)}
    {gate : ∀ (a : Fin RT.letters) (Q : List (Fin RT.letters)),
      OExpr RT.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    (hgR : ∀ a Q, readSlots (gate a Q) = []) {W Q : List (Fin RT.letters)}
    (hsig : (⟨_, _, LiftedLetters.typedImage I ρ e hU⟩ : Σ a b, OExpr RT.signature a b) =
      ⟨_, _, readFold far dualL nextPort gate W Q⟩)
    {d : ℕ} (τ : List (Fin d)) (ℓ : Expr.Labels RT.Perms R₀.readerCount e)
    (hℓ : T.liftSlotLabels I laws hreaders ρ e hU τ = some ℓ) (σ : TSel R₀.readerCount) (hσ : TSel.letters σ = u) :
    (∀ i < W.length, (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ σ).pos i = slotVal τ i) ∧
      ∀ j < W.length, (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ σ).pos
        (W.length + (innerPort nextPort W Q).length + j) = slotVal τ (W.length + j) := by
  unfold LiftedLetters.liftSlotLabels at hℓ
  obtain ⟨ℓT, hT1, rfl⟩ := Option.map_eq_some_iff.mp hℓ
  obtain ⟨hc, hv⟩ := slotLabels_spec (laws := laws) hT1
  have hout := T.outSel_typedImage R₀.readerCount hreaders I couponOutT couponOutL hco couponLettersL ρ e hU
    ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) σ hσ
  have htl : LiftedLetters.typedLabel I R₀.readerCount hreaders ρ e hU
      ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) = ℓT :=
    Equiv.apply_symm_apply _ _
  rw [htl] at hout
  have hz := T.letters_selWord R₀.readerCount hreaders σ (leftLift T.σ u ρ) hσ
  have hpos : ∀ k, (T.outSelL R₀.readerCount hreaders couponOutL ρ e
      ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) σ).pos k =
      RT.posOf (outSel couponOutT (LiftedLetters.typedImage I ρ e hU) ℓT
        (T.selWord R₀.readerCount hreaders σ (leftLift T.σ u ρ))) k := by
    intro k
    rw [hout, T.posOf_selWord R₀.readerCount hreaders]
  have hsw := letters_readSelW (LiftedLetters.typedImage I ρ e hU) ℓT
  rw [readLetters_of_readFold far dualL nextPort gate hgR hsig] at hsw
  have hvs : readVals (LiftedLetters.typedImage I ρ e hU) ℓT =
      (readSelW (LiftedLetters.typedImage I ρ e hU) ℓT).map (fun x => x.2.val) :=
    (vals_readSelW _ ℓT).symm
  obtain ⟨m, hm, ho⟩ := outSel_of_readFold far dualL nextPort gate hgR hsig couponLettersT ℓT hc _ hz _ hsw hvs
  have hlen : (readSelW (LiftedLetters.typedImage I ρ e hU) ℓT).length = W.length + W.length := by
    have := congrArg List.length hsw
    simp only [SelWord.letters, List.length_map, List.length_append, List.length_reverse] at this
    exact this
  have hP := posOf_readSelW (LiftedLetters.typedImage I ρ e hU) ℓT hv
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rw [hpos, ho, posOf_append_lt _ _ (by rw [List.length_take]; omega), List.take_eq_take_min,
      show RT.posOf ((readSelW (LiftedLetters.typedImage I ρ e hU) ℓT).take
        (min W.length (readSelW (LiftedLetters.typedImage I ρ e hU) ℓT).length)) i =
        RT.posOf (readSelW (LiftedLetters.typedImage I ρ e hU) ℓT) i by
          unfold RecordDatum.posOf
          rw [List.getElem?_take_of_lt (by omega)], hP]
  · have hlt : ((readSelW (LiftedLetters.typedImage I ρ e hU) ℓT).take W.length).length = W.length := by
      rw [List.length_take]; omega
    rw [hpos, ho, ← hm, show W.length + m.length + j =
      ((readSelW (LiftedLetters.typedImage I ρ e hU) ℓT).take W.length).length + (m.length + j) by omega,
      posOf_append_add, posOf_append_add]
    unfold RecordDatum.posOf
    rw [List.getElem?_drop]
    exact hP (W.length + j)

end ReadFold

/-! ## The strips of the private expression at the kit -/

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

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))


/-- **The turn slots carried by a strip table**: on a target `F Q Fᵛ` over a source `Q`, the far letter `i` of `F`
carries the slot `i` and the slot `2m - 1 - i` of its dual, the letter `j` of `Fᵛ` the slot `m + j` and the slot
`m - 1 - j` of its far letter, `m` the length of `F`: on the diagonal of the read cup both sides carry all the slots. -/
def privStripTurns (ws : WordProgram) (s t : ℕ × Bool) : List (ℕ × ℕ) :=
  let m := ((portWordAt ws t).length - (portWordAt ws s).length) / 2
  (List.range m).map (fun i => (i, i)) ++
    ((List.range m).map (fun j => (m + (portWordAt ws s).length + j, m + j)) ++
      ((List.range m).map (fun i => (i, 2 * m - 1 - i)) ++
        (List.range m).map (fun j => (m + (portWordAt ws s).length + j, m - 1 - j))))

variable {X B V}

set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (𝐑) (𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

/-- **A strip table of the private expression carries its turn slots** (`TablePassL`): it passes
no letter, and at the labels read from its slots its output reads the slot of every far letter of its target at that
letter and the slot of every dual letter at its letter after the source. -/
theorem privTablePassL_strip (rail : Letter → Bool) (leafL : ℕ → Bool) (ws : WordProgram) {d : ℕ} {l : ℕ}
    {s t : ℕ × Bool} (hl : plusStripL X l = true) (hlf : leafL l = false)
    {e : OExpr (plusRD X (𝐑) (𝐱)).signature ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))
      ((portWordAt ws t).map (plusLo X (𝐑) (𝐱)))}
    (he : (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e) :
    TablePassL (𝐗) ws (𝐜𝐮) (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X B V) leafL (plusStripL X) ws (d := d))
      (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws) (privPasses X (𝐑) leafL ws)
      (fun _ s t => privStripTurns ws s t) l s t := by
  intro ρ τ σ hσ hτ hC
  have hne := plusStripL_ne_trLabel X l hl
  refine ⟨fun j _ hp => ?_, fun p hp => ?_⟩
  · rcases hp with hp | hp
    · exact absurd hp.1 hne
    · rw [hlf] at hp
      exact absurd hp.1 Bool.false_ne_true
  have he' : plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) = some e := he
  have hU := plusIslandI_untwisted X B V l _ _ e hne he'
  obtain ⟨W, hW, -, hQ, hv, he0⟩ := plusIslandTableI_stripEntry X B V l _ _ e hl he'
  have gl := plusGateLaws X (𝐑) (𝐱)
  have hgR : ∀ a Q, readSlots (plusStripGate X (𝐑) (𝐱) a Q) = [] := fun a Q =>
    readSlots_of_forcedBy _ (plusStripGate_forced X (𝐑) (𝐱) a Q)
  -- the labels read from the slots
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (𝐓𝐋𝐔).liftSlotLabels (plusTypedImage X (𝐑) (𝐱)) (plusTD_laws X (𝐑) (𝐱)) (𝐡𝐫𝐝) ρ e hU τ =
      some ℓ := by
    have h1 := hC.1
    rw [he] at h1
    dsimp only at h1
    split at h1
    · exact Option.isSome_iff_exists.mp h1
    · rename_i hn
      exact absurd hU hn
  have hF : privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws l s t ρ τ σ =
      (𝐓𝐋𝐔).outSelL (fun a => (plusRD X (𝐑) (𝐱)).readerCount a) (𝐡𝐫𝐝) (plusCouponOutLS X (𝐑) (𝐱)) ρ e ℓ σ := by
    simp only [privTabF, LiftedLetters.liftTabF, LiftedLetters.liftEntryF, he]
    split
    · rename_i h'
      have k : (𝐓𝐋𝐔).liftSlotLabels (plusTypedImage X (𝐑) (𝐱)) (plusTD_laws X (𝐑) (𝐱)) (𝐡𝐫𝐝) ρ e h' τ = some ℓ := hℓ
      erw [k]
      rfl
    · rename_i hn
      exact absurd hU hn
  -- the typed image is the read gate of the typed word
  have hsig : (⟨_, _, LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU⟩ :
      Σ a b, OExpr (plusTDatum X (𝐑) (𝐱)).signature a b) =
      ⟨_, _, readFold (farOf (lineTest (plusML X (𝐑) (𝐱))) ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false))))
        (dualOf (plusTDatum X (𝐑) (𝐱)) (lineTest (plusML X (𝐑) (𝐱)))
          ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false))))
        (typedNext (𝐓𝐋𝐔) (fun P => P ∈ SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋)) (coreGood (𝕋))
            (lineTest (plusML X (𝐑) (𝐱)))
          ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false))))
        (typedGate (𝐓𝐋𝐔) (fun P => P ∈ SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋)) (coreGood (𝕋))
            (lineTest (plusML X (𝐑) (𝐱))) ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false))) _ _ _ _ gl
          (plusTypedImage X (𝐑) (𝐱)))
        ((𝐓𝐋𝐔).word W ρ) ((𝐓𝐋𝐔).word ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))) ρ)⟩ := by
    subst he0
    exact (congrArg (fun x => (⟨_, _, x⟩ : Σ a b, OExpr (plusTDatum X (𝐑) (𝐱)).signature a b))
      (typedImage_castTarget (plusTypedImage X (𝐑) (𝐱)) ρ hv _ _)).trans ((sigma_castTarget _ _).trans
        (gl.sigma_typedImage_readFold (plusTypedImage X (𝐑) (𝐱)) hW hQ ρ ((untwisted_castTarget hv _).mp hU)))
  obtain ⟨H1, H2⟩ := outSelL_pos_readFold (𝐓𝐋𝐔) (plusTypedImage X (𝐑) (𝐱)) (plusTD_laws X (𝐑) (𝐱)) (𝐡𝐫𝐝)
    (plusCouponOutS X (𝐑) (𝐱)) (plusCouponOutLS X (𝐑) (𝐱)) (plusCouponOutLS_spec X (𝐑) (𝐱))
    (plusCouponOutLS_letters X (𝐑) (𝐱)) (plusCouponOutS_letters X (𝐑) (𝐱)) ρ e hU
    (readSlots_typedGate gl (plusTypedImage X (𝐑) (𝐱)) hgR) hsig τ ℓ hℓ σ hσ
  -- the lengths
  have hinT : (innerPort (typedNext (𝐓𝐋𝐔) (fun P => P ∈ SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋))
      (coreGood (𝕋)) (lineTest (plusML X (𝐑) (𝐱)))
      ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false)))) ((𝐓𝐋𝐔).word W ρ)
      ((𝐓𝐋𝐔).word ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))) ρ)).length = (portWordAt ws s).length := by
    rw [gl.innerPort_typed W hW _ hQ ρ, LiftedLetters.length_word, List.length_map]
  have hinU := innerPort_of_leg (𝐓𝐋𝐔) gl W _ hQ
  have hlt : (portWordAt ws t).length = W.length + ((portWordAt ws s).length + W.length) := by
    have h := congrArg List.length hv
    rw [hinU, List.length_append, List.length_append, List.length_reverse] at h
    erw [List.length_map, List.length_map, List.length_map, List.length_map] at h
    exact h.symm
  have hWl : ((𝐓𝐋𝐔).word W ρ).length = W.length := LiftedLetters.length_word _ _ _
  have hm : ((portWordAt ws t).length - (portWordAt ws s).length) / 2 = W.length := by omega
  have hn : nTurns (𝐗) ws (𝐜𝐮) (.table l s t) = W.length + W.length := by
    have hs2 : (⟨_, _, e⟩ : Σ a b, OExpr (plusRD X (𝐑) (𝐱)).signature a b) =
        ⟨_, _, readFold (farOf (routeLine X (𝐑)) (plusGateL₀ X (𝐑)))
          (dualOf (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑)))
          (portNext (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑))
            (SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋)))
          (plusStripGate X (𝐑) (𝐱)) W ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))⟩ := by
      rw [he0]
      exact sigma_castTarget _ _
    have h := length_readSlots_of_readFold _ _ _ _ hgR hs2
    simp only [nTurns, wordCoords, turnCoords, he]
    exact h.trans (two_mul _)
  have hs3 : (portWordAt ws s).length = 3 := by
    have h3 : ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))).length = 3 := by
      simp only [SymPlGH.Record.Direct.legPorts, List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with h | h <;> rw [h] <;> simp [legW, enlargedLegWord]
    simpa using h3
  have hfar : (RouteCoupons.farWordOf (portWordAt ws t)).length = W.length := by
    simp only [RouteCoupons.farWordOf, List.length_take]
    omega
  have hdg := hC.2.2 hl
  rw [hfar] at hdg
  simp only [privStripTurns, hm, List.mem_append, List.mem_map, List.mem_range] at hp
  rw [hF]
  rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · refine ⟨by omega, by rw [hn]; omega, ?_⟩
    exact H1 i (by rw [hWl]; exact hi)
  · refine ⟨by omega, by rw [hn]; omega, ?_⟩
    have := H2 j (by rw [hWl]; exact hj)
    rw [hWl, hinT] at this
    exact this
  · refine ⟨by omega, by rw [hn]; omega, ?_⟩
    dsimp only
    exact (H1 i (by rw [hWl]; exact hi)).trans (hdg i hi)
  · refine ⟨by omega, by rw [hn]; omega, ?_⟩
    have := H2 j (by rw [hWl]; exact hj)
    rw [hWl, hinT] at this
    dsimp only
    refine this.trans ?_
    rw [hdg (W.length - 1 - j) (by omega), show 2 * W.length - 1 - (W.length - 1 - j) = W.length + j by omega]

end Kit

end SymPlGH.Paper.Section14Record
