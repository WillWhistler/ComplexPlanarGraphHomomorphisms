module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveStrips
public import SymPlGH.Even.Direct.EntryLinks
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Even.Direct.Route.RouteFlowCores

/-!
# The leaves of the private expression carry their turn slots (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

An entry whose typed image at a right lift has the links of a leaf of `n` letters (`EntryLinks` at `dlOrig n`,
`dlSteps n`) and is compatible where the four slots of every letter `j` read the position of the letter `j + 1` of its
input outputs, at the labels read from its slots on that diagonal, the slot `4j + i` at its letter `j` for every
`i < 4` (`outSelL_pos_leaf`): the origin of the letter `j` is the slot `4j`, and the four slots agree on the diagonal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

section Leaf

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

theorem getD_dlOrig {n j : ℕ} (hj : j < n) : (dlOrig n).getD j .occOut = .turn (4 * j) := by
  simp [dlOrig, List.getD_eq_getElem?_getD, hj]

include hco couponLettersL in
/-- **The output of an entry whose typed image is a leaf, at the labels read from its slots on the diagonal**: the letter `j` of the output reads each of the four slots `4j + i`. -/
theorem outSelL_pos_leaf (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (hU : Expr.Untwisted T.σ e) {carriesT : Fin RT.signature.coupons → Bool} (n : ℕ)
    (hlinks : EntryLinks laws couponOutT carriesT (LiftedLetters.typedImage I ρ e hU) (dlOrig n) (dlSteps n))
    (hcompat : ∀ ℓT (z : SelWord RT), z.letters = T.word u (leftLift T.σ u ρ) →
      RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT →
      (∀ j < n, ∀ i < 4, (readVals (LiftedLetters.typedImage I ρ e hU) ℓT).getD (4 * j + i) 0 = RT.posOf z (j + 1)) →
      ExprCompat laws couponOutT carriesT (LiftedLetters.typedImage I ρ e hU) ℓT z)
    {d : ℕ} (τ : List (Fin d)) (ℓ : Expr.Labels RT.Perms R₀.readerCount e)
    (hℓ : T.liftSlotLabels I laws hreaders ρ e hU τ = some ℓ) (σ : TSel R₀.readerCount) (hσ : TSel.letters σ = u)
    (hdiag : ∀ j < n, ∀ i < 4, slotVal τ (4 * j + i) = σ.pos (j + 1)) :
    ∀ j < n, ∀ i < 4, (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ σ).pos j = slotVal τ (4 * j + i) := by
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
  have hrv : ∀ k, (readVals (LiftedLetters.typedImage I ρ e hU) ℓT).getD k 0 = slotVal τ k := by
    intro k
    rw [hv]
    unfold slotVal
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  have hzp := T.posOf_selWord R₀.readerCount hreaders σ (leftLift T.σ u ρ)
  have hcp := hcompat ℓT _ hz hc fun j hj i hi => by rw [hrv, hzp]; exact hdiag j hj i hi
  obtain ⟨hO, -⟩ := hlinks.2.2.2 ℓT _ hz hc hcp
  intro j hj i hi
  have hjv : j < (T.word v (leftLift T.σ v ρ)).length := by
    have hl : (dlOrig n).length = n := by simp [dlOrig]
    rw [← hlinks.1, hl]
    exact hj
  have h1 := hO j hjv (by rw [getD_dlOrig hj]; exact PosSrc.noConfusion)
  rw [getD_dlOrig hj] at h1
  have h2 : (T.outSelL R₀.readerCount hreaders couponOutL ρ e
      ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) σ).pos j =
      RT.posOf (outSel couponOutT (LiftedLetters.typedImage I ρ e hU) ℓT
        (T.selWord R₀.readerCount hreaders σ (leftLift T.σ u ρ))) j := by
    rw [hout, T.posOf_selWord R₀.readerCount hreaders]
  rw [h2, h1]
  show (readVals (LiftedLetters.typedImage I ρ e hU) ℓT).getD (4 * j) 0 = _
  have h0 := hdiag j hj 0 (by omega)
  rw [Nat.add_zero] at h0
  rw [hrv, h0, hdiag j hj i hi]

end Leaf

/-! ## The turn slots carried by the tables of the private expression -/

/-- **The turn slots carried by a leaf table**: the letter `j` of its target carries its four slots `4j, …, 4j + 3`. -/
def privLeafTurns (ws : WordProgram) (t : ℕ × Bool) : List (ℕ × ℕ) :=
  (List.range (portWordAt ws t).length).flatMap fun j => (List.range 4).map fun i => (j, 4 * j + i)

/-- **The turn slots carried by the tables of the private expression**: at the transport label `trL` the new current
its slot `0`, at a strip the far letters and their duals their slots, at a leaf every letter its four slots, nothing
elsewhere. -/
def privTabTurns (trL : ℕ) (stripL leafL : ℕ → Bool) (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) : List (ℕ × ℕ) :=
  if l = trL then [(0, 0)] else if stripL l then privStripTurns ws s t else if leafL l then privLeafTurns ws t else []


/-- **The table nodes of an expression with an expansion have entries.** -/
theorem tableNode_entry {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
    {ws : WordProgram} : ∀ {c : CExpr R.signature} {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ x ∈ CExpr.tableNodesT c,
      ∃ e, X.table x.1 (portWordAt ws x.2.1) (portWordAt ws x.2.2) = some e
  | .table l s t, _, _, h, x, hx => by
      simp only [CExpr.tableNodesT, List.mem_singleton] at hx
      subst hx
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      exact ⟨e, he⟩
  | .comp f g, _, _, h, x, hx => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      rcases List.mem_append.mp hx with hx | hx
      · exact tableNode_entry hf x hx
      · exact tableNode_entry hg x hx
  | .tensor f g, _, _, h, x, hx => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      rcases List.mem_append.mp hx with hx | hx
      · exact tableNode_entry hf x hx
      · exact tableNode_entry hg x hx
  | .occ _, _, _, _, x, hx | .read _, _, _, _, x, hx | .select _, _, _, _, x, hx | .identity _, _, _, _, x, hx
  | .cup _, _, _, _, x, hx | .cap _, _, _, _, x, hx => by simp [CExpr.tableNodesT] at hx

/-- A table whose turn slots agree passes its letters and carries its turn slots alike. -/
theorem tablePassL_of_turns_eq {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] {d : ℕ}
    {X : CompressedExpansion R₀.signature} {ws : WordProgram}
    {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
    {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
    {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
    {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
    {l : ℕ} {s t : ℕ × Bool} (h : tabTurns' l s t = tabTurns l s t)
    (hP : TablePassL X ws letterCup tabC tabF passes tabTurns l s t) :
    TablePassL X ws letterCup tabC tabF passes tabTurns' l s t := by
  unfold TablePassL at hP ⊢
  rw [h]
  exact hP

/-! ## The leaf tables of an expression with its island cores on the words of the leaves -/

section LeafNodes

variable {n : ℕ} {S : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool} {Zs : List Word}
  {ws : WordProgram} {trL : ℕ}

/-- **An expression whose tables have the condition of the tables of the cores has its leaves on the words of the
leaves.** -/
theorem leafNodesAt_of_coreTab
    (hdisj : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false) :
    ∀ c : CExpr S, (∀ g, COccurs g c → CoreTab closeL localL stripL leafL Zs ws trL g) → LeafNodesAt leafL Zs ws c
  | .table l s t, h => fun hl => by
      have hc := h _ COccurs.refl
      rcases hc.2 with hc | hc
      · obtain ⟨h1, h2⟩ := hdisj l hl
        rw [Bool.or_eq_true, h1, h2] at hc
        exact absurd hc (by simp)
      · exact hc.2
  | .comp f g, h => ⟨leafNodesAt_of_coreTab hdisj f fun x hx => h x (.compL hx),
      leafNodesAt_of_coreTab hdisj g fun x hx => h x (.compR hx)⟩
  | .tensor f g, h => ⟨leafNodesAt_of_coreTab hdisj f fun x hx => h x (.tens_l hx),
      leafNodesAt_of_coreTab hdisj g fun x hx => h x (.tens_r hx)⟩
  | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cup _, _ | .cap _, _ => trivial

/-- **An expression with its tables off the transport label inside its island cores, whose island cores have the
condition of the tables of the cores, has its leaves on the words of the leaves** (the leaf label is no transport
label). -/
theorem leafNodesAt_of_shape (island : CExpr S → Bool) (hleafTr : leafL trL = false)
    (hdisj : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false) :
    ∀ c : CExpr S, CExpr.CoreTablesIn (fun l => decide (l ≠ trL)) island c →
      (∀ J, COccurs J c → island J = true → ∀ g, COccurs g J → CoreTab closeL localL stripL leafL Zs ws trL g) →
      LeafNodesAt leafL Zs ws c
  | .table l s t, h, _ => fun hl => by
      have hlt : l = trL := by simpa [CExpr.CoreTablesIn] using h
      subst hlt
      rw [hleafTr] at hl
      exact absurd hl Bool.false_ne_true
  | .comp f g, h, hJ => by
      by_cases hi : island (.comp f g) = true
      · exact leafNodesAt_of_coreTab hdisj _ (hJ _ COccurs.refl hi)
      · have hi' : island (.comp f g) = false := by simpa using hi
        exact ⟨leafNodesAt_of_shape island hleafTr hdisj f (h.comp_left hi')
            fun J hJ' => hJ J (.compL hJ'),
          leafNodesAt_of_shape island hleafTr hdisj g (h.comp_right hi') fun J hJ' => hJ J (.compR hJ')⟩
  | .tensor f g, h, hJ => ⟨leafNodesAt_of_shape island hleafTr hdisj f h.1 fun J hJ' => hJ J (.tens_l hJ'),
      leafNodesAt_of_shape island hleafTr hdisj g h.2 fun J hJ' => hJ J (.tens_r hJ')⟩
  | .occ _, _, _ | .read _, _, _ | .select _, _, _ | .identity _, _, _ | .cup _, _, _ | .cap _, _, _ => trivial

end LeafNodes

/-! ## The tables of the private expression at the kit -/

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

theorem exists_dl_of_coreLeafL {l : ℕ} (hl : coreLeafL (𝐤) l = true) : ∃ sh, (𝐤) l = some (.dl sh) := by
  unfold coreLeafL at hl
  split at hl
  · rename_i sh h
    exact ⟨sh, h⟩
  · exact absurd hl Bool.false_ne_true

theorem coreLeafL_trLabel : coreLeafL (𝐤) (plusTrLabel X (𝐑)) = false := by
  unfold coreLeafL
  rw [routeCoreOf_transportLabel X]

theorem coreStrip_leaf_false {l : ℕ} (hl : coreStripL (𝐤) l = true) : coreLeafL (𝐤) l = false := by
  cases h : coreLeafL (𝐤) l with
  | false => rfl
  | true => rw [(coreLeaf_disj _ l h).2] at hl; exact absurd hl Bool.false_ne_true

theorem coreLeafL_ne_trLabel (l : ℕ) (hl : coreLeafL (𝐤) l = true) : l ≠ plusTrLabel X (𝐑) := by
  rintro rfl
  unfold coreLeafL at hl
  rw [routeCoreOf_transportLabel X] at hl
  exact Bool.false_ne_true hl

/-- **A leaf table of the private expression carries its turn slots** (`TablePassL`): it passes no letter,
and on the diagonal of its clause its output reads at its letter `j` each of the four slots `4j, …, 4j + 3`, when its
typed images have the links of a leaf and are compatible on the diagonal, and the letters of its target are unsummed
letters between the two letters of the rail. -/
theorem privTablePassL_leaf (rail : Letter → Bool) (ws : WordProgram) {d : ℕ} {l : ℕ} {s t : ℕ × Bool}
    (hleaf : coreLeafL (𝐤) l = true)
    {e : OExpr (plusRD X (𝐑) (𝐱)).signature ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))
      ((portWordAt ws t).map (plusLo X (𝐑) (𝐱)))}
    (he : (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e)
    {carriesT : Fin (plusTDatum X (𝐑) (𝐱)).signature.coupons → Bool}
    (hLL : ∀ (hU : Expr.Untwisted (𝐓𝐋𝐔).σ e) (ρ : Equiv.Perm (ClassVariant D DL DR C)),
      EntryLinks (plusTD_laws X (𝐑) (𝐱)) (plusCouponOutS X (𝐑) (𝐱)) carriesT
          (LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU) (dlOrig (portWordAt ws t).length)
          (dlSteps (portWordAt ws t).length) ∧
        ∀ ℓT (z : SelWord (plusTDatum X (𝐑) (𝐱))),
          z.letters = (𝐓𝐋𝐔).word ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))
            (leftLift (𝐓𝐋𝐔).σ ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))) ρ) →
          (plusTDatum X (𝐑) (𝐱)).ConsistentNode (plusTD_laws X (𝐑) (𝐱))
            (LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU) ℓT →
          (∀ j < (portWordAt ws t).length, ∀ i < 4,
            (readVals (LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU) ℓT).getD (4 * j + i) 0 =
              (plusTDatum X (𝐑) (𝐱)).posOf z (j + 1)) →
          ExprCompat (plusTD_laws X (𝐑) (𝐱)) (plusCouponOutS X (𝐑) (𝐱)) carriesT
            (LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU) ℓT z)
    (hlen : (portWordAt ws s).length = (portWordAt ws t).length + 2)
    (hT : ∀ y ∈ portWordAt ws t, plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) y) = false)
    (hZ : ∀ j < (portWordAt ws t).length, ∀ h : j + 1 < ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))).length,
      plusSm X (𝐑) (𝐱) ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))[j + 1] = false) :
    TablePassL (𝐗) ws (𝐜𝐮) (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d :=
        d))
      (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws) (privPasses X (𝐑) (coreLeafL (𝐤)) ws)
      (fun _ _ t => privLeafTurns ws t) l s t := by
  intro ρ τ σ hσ hτ hC
  have hne := coreLeafL_ne_trLabel l hleaf
  have he' : plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) = some e := he
  have hU := plusIslandI_untwisted X B V l _ _ e hne he'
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
  have hdiag : ∀ j < (portWordAt ws t).length, ∀ i < 4, slotVal τ (4 * j + i) = σ.pos (j + 1) := by
    intro j hj i hi
    have hj' : j + 1 < ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))).length := by rw [List.length_map]; omega
    exact hC.2.1 hleaf hT j hj hj' (hZ j hj hj') i hi
  obtain ⟨hl, hc⟩ := hLL hU ρ
  have H := outSelL_pos_leaf (𝐓𝐋𝐔) (plusTypedImage X (𝐑) (𝐱)) (plusTD_laws X (𝐑) (𝐱)) (𝐡𝐫𝐝)
    (plusCouponOutS X (𝐑) (𝐱)) (plusCouponOutLS X (𝐑) (𝐱)) (plusCouponOutLS_spec X (𝐑) (𝐱))
    (plusCouponOutLS_letters X (𝐑) (𝐱)) ρ e hU _ hl hc τ ℓ hℓ σ hσ hdiag
  refine ⟨fun j _ hp => ?_, fun p hp => ?_⟩
  · rcases hp with hp | ⟨-, hj, hcont⟩
    · exact absurd hp.1 hne
    · rw [hcont]
      refine ⟨by omega, ?_⟩
      rw [hF]
      exact (H j hj 0 (by omega)).trans (hdiag j hj 0 (by omega))
  simp only [privLeafTurns, List.mem_flatMap, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, i, hi, rfl⟩ := hp
  refine ⟨hj, ?_, by rw [hF]; exact H j hj i hi⟩
  have hsrc := (hl.2.2.1 (PosSrc.turn (4 * j + 2), PosSrc.turn (4 * j + 3)) (by
    simp only [dlSteps, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨j, hj, Or.inr (Or.inr (Or.inl rfl))⟩)).2.1
  have h3 : 4 * j + 3 < (readSlots (LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU)).length := hsrc
  have h4 := lt_of_lt_of_eq h3 (length_readSlots_typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU)
  simp only [nTurns, wordCoords, turnCoords, he]
  exact lt_of_le_of_lt (by omega) h4

/-- **The tables of the private expression pass their letters and carry their turn slots** (`TablesPassL`): the
transports as in `D⁺`, the strips and the leaves of the island cores at their turn slots, the other island entries
carrying none; when the typed images of the leaf entries have the links of a leaf and are compatible on the diagonal,
and every leaf table of the expression has an unsummed target between the two letters of the rail. -/
theorem privTablesPassL (rail : Letter → Bool) (ws : WordProgram) {d : ℕ}
    {carriesT : Fin (plusTDatum X (𝐑) (𝐱)).signature.coupons → Bool}
    (hLL : ∀ (l : ℕ) (us vs : Word)
      (e : OExpr (plusRD X (𝐑) (𝐱)).signature (us.map (plusLo X (𝐑) (𝐱))) (vs.map (plusLo X (𝐑) (𝐱)))),
      coreLeafL (𝐤) l = true → plusIslandTableI X B V l us vs = some e →
      (∀ y ∈ vs, plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) y) = false) →
      ∀ (hU : Expr.Untwisted (𝐓𝐋𝐔).σ e) (ρ : Equiv.Perm (ClassVariant D DL DR C)),
      EntryLinks (plusTD_laws X (𝐑) (𝐱)) (plusCouponOutS X (𝐑) (𝐱)) carriesT
          (LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU) (dlOrig vs.length) (dlSteps vs.length) ∧
        ∀ ℓT (z : SelWord (plusTDatum X (𝐑) (𝐱))),
          z.letters = (𝐓𝐋𝐔).word (us.map (plusLo X (𝐑) (𝐱))) (leftLift (𝐓𝐋𝐔).σ (us.map (plusLo X (𝐑) (𝐱))) ρ) →
          (plusTDatum X (𝐑) (𝐱)).ConsistentNode (plusTD_laws X (𝐑) (𝐱))
            (LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU) ℓT →
          (∀ j < vs.length, ∀ i < 4,
            (readVals (LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU) ℓT).getD (4 * j + i) 0 =
              (plusTDatum X (𝐑) (𝐱)).posOf z (j + 1)) →
          ExprCompat (plusTD_laws X (𝐑) (𝐱)) (plusCouponOutS X (𝐑) (𝐱)) carriesT
            (LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU) ℓT z) :
    ∀ (c : CExpr (plusRD X (𝐑) (𝐱)).signature) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ},
    CExpr.expandVars (𝐗) ws c = some (E, ps) →
    (∀ x ∈ CExpr.tableNodesT c, coreLeafL (𝐤) x.1 = true →
      (portWordAt ws x.2.1).length = (portWordAt ws x.2.2).length + 2 ∧
      (∀ y ∈ portWordAt ws x.2.2, plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) y) = false) ∧
      ∀ j < (portWordAt ws x.2.2).length, ∀ h : j + 1 < ((portWordAt ws x.2.1).map (plusLo X (𝐑) (𝐱))).length,
        plusSm X (𝐑) (𝐱) ((portWordAt ws x.2.1).map (plusLo X (𝐑) (𝐱)))[j + 1] = false) →
    TablesPassL (𝐗) ws (𝐜𝐮) (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d
        := d))
      (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws) (privPasses X (𝐑) (coreLeafL (𝐤)) ws)
      (privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws) c
  | .occ _, _, _, _, _ => trivial
  | .read _, _, _, _, _ => trivial
  | .select _, _, _, _, _ => trivial
  | .identity _, _, _, _, _ => trivial
  | .cup _, _, _, _, _ => trivial
  | .cap _, _, _, _, _ => trivial
  | .table l s t, _, _, h, hN => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      show TablePassL _ _ _ _ _ _ _ l s t
      by_cases htr : l = plusTrLabel X (𝐑)
      · subst htr
        refine tablePassL_of_turns_eq (tabTurns := plusTabTurns) (by simp [privTabTurns, plusTabTurns]) ?_
        exact privTablePassL_tr (isl := kitIslandTableI X B V) ws (coreLeafL (𝐤)) (coreStripL (𝐤)) coreLeafL_trLabel he
      by_cases hsl : coreStripL (𝐤) l = true
      · refine tablePassL_of_turns_eq (tabTurns := fun _ s t => privStripTurns ws s t)
          (by simp [privTabTurns, htr, hsl]) ?_
        exact privTablePassL_strip rail (coreLeafL (𝐤)) ws hsl ((coreStrip_leaf_false hsl)) he
      by_cases hlf : coreLeafL (𝐤) l = true
      · refine tablePassL_of_turns_eq (tabTurns := fun _ _ t => privLeafTurns ws t)
          (by simp [privTabTurns, htr, hsl, hlf]) ?_
        obtain ⟨hlen, hZt, hZ⟩ := hN (l, s, t) (by simp [CExpr.tableNodesT]) hlf
        exact privTablePassL_leaf rail ws hlf he (hLL l _ _ e hlf he hZt) hlen hZt hZ
      · intro ρ τ σ _ _ _
        refine ⟨fun j _ hp => ?_, fun p hp => ?_⟩
        · rcases hp with hp | hp
          · exact absurd hp.1 htr
          · exact absurd hp.1 hlf
        · simp [privTabTurns, htr, hsl, hlf] at hp
  | .comp f g, _, _, h, hN => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨privTablesPassL rail ws hLL f hf fun x hx => hN x (List.mem_append_left _ hx),
        privTablesPassL rail ws hLL g hg fun x hx => hN x (List.mem_append_right _ hx)⟩
  | .tensor f g, _, _, h, hN => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨privTablesPassL rail ws hLL f hf fun x hx => hN x (List.mem_append_left _ hx),
        privTablesPassL rail ws hLL g hg fun x hx => hN x (List.mem_append_right _ hx)⟩

/-- **The words of the leaves of the island data of `D⁺` are words of unsummed letters**: the strings of the wires of
the blocks of the listed readouts are words of old letters. -/
theorem plusIslandI_Zs_unsummed {Z : Word} (hZ : Z ∈ plusIslandI_Zs X B) :
    ∀ y ∈ Z, plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) y) = false := by
  obtain ⟨k, hk, hk'⟩ := List.mem_filterMap.mp hZ
  simp only [readoutKeys, List.mem_flatMap, List.mem_map] at hk
  obtain ⟨s, -, d, -, rfl⟩ := hk
  simp only [readoutKey, Option.some.injEq] at hk'
  subst hk'
  intro y hy
  rw [List.take_left] at hy
  exact plusSm_old X (𝐑) (𝐱) (B.old _ y hy)

/-- **The targets of the leaf tables of an expression with its leaves on the words of the leaves are words of unsummed
letters.** -/
theorem leafNodes_unsummed (ws : WordProgram) : ∀ c : CExpr (plusRD X (𝐑) (𝐱)).signature,
    LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) ws c →
    ∀ x ∈ CExpr.tableNodesT c, coreLeafL (𝐤) x.1 = true →
      ∀ y ∈ portWordAt ws x.2.2, plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) y) = false
  | .table l s t, h, x, hx, hl => by
      simp only [CExpr.tableNodesT, List.mem_singleton] at hx
      subst hx
      exact plusIslandI_Zs_unsummed (h hl)
  | .comp f g, h, x, hx, hl => by
      rcases List.mem_append.mp hx with hx | hx
      · exact leafNodes_unsummed ws f h.1 x hx hl
      · exact leafNodes_unsummed ws g h.2 x hx hl
  | .tensor f g, h, x, hx, hl => by
      rcases List.mem_append.mp hx with hx | hx
      · exact leafNodes_unsummed ws f h.1 x hx hl
      · exact leafNodes_unsummed ws g h.2 x hx hl
  | .occ _, _, x, hx, _ | .read _, _, x, hx, _ | .select _, _, x, hx, _ | .identity _, _, x, hx, _
  | .cup _, _, x, hx, _ | .cap _, _, x, hx, _ => by simp [CExpr.tableNodesT] at hx

/-- **The source of a leaf entry of the island table of `D⁺`** is its target between the two letters of the rail of
its side. -/
theorem plusIslandTableI_leaf_source {l : ℕ} {sh : Bool} (hl : (𝐤) l = some (.dl sh)) {u v : Word}
    {e : OExpr (plusRD X (𝐑) (𝐱)).signature (u.map (plusLo X (𝐑) (𝐱))) (v.map (plusLo X (𝐑) (𝐱)))}
    (he : plusIslandTableI X B V l u v = some e) :
    u = [((𝕋).L.strand sh, true)] ++ (v ++ [((𝕋).L.strand sh, false)]) := by
  have htr := ne_plusTrLabel_of_coreOf X hl
  have he' : kitIslandTableI X B V l u v = some e := by
    rw [← plusEvalTableT_ne X (𝐑) (𝐱) (kitIslandTableI X B V) htr u v]
    exact he
  rcases kitIslandTableI_cases X B V he' with ⟨s, b, hb, rfl, -⟩ | ⟨k, e₀, hk, -, hke, -⟩
  · rw [kitCloseLabel_coreOf X B V s hb] at hl
    cases hl
  · rw [hl] at hk
    cases hk
    simp only [kitCoreAt, RouteCoupons.coreAt] at hke
    split_ifs at hke with h₁
    exact h₁

/-- **The leaf tables of an expression with its leaves on the words of the leaves have the facts asked by
`privTablesPassL`**: the source two letters longer than the target, the letters of the target and the inner letters of
the source unsummed. -/
theorem leafNodes_facts (rail : Letter → Bool) (ws : WordProgram) (c : CExpr (plusRD X (𝐑) (𝐱)).signature)
    {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws c = some (E, ps))
    (hLN : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) ws c) :
    ∀ x ∈ CExpr.tableNodesT c, coreLeafL (𝐤) x.1 = true →
      (portWordAt ws x.2.1).length = (portWordAt ws x.2.2).length + 2 ∧
      (∀ y ∈ portWordAt ws x.2.2, plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) y) = false) ∧
      ∀ j < (portWordAt ws x.2.2).length, ∀ h : j + 1 < ((portWordAt ws x.2.1).map (plusLo X (𝐑) (𝐱))).length,
        plusSm X (𝐑) (𝐱) ((portWordAt ws x.2.1).map (plusLo X (𝐑) (𝐱)))[j + 1] = false := by
  intro x hx hl
  have hZ := leafNodes_unsummed ws c hLN x hx hl
  obtain ⟨sh, hsh⟩ := exists_dl_of_coreLeafL hl
  obtain ⟨e, he⟩ := tableNode_entry hE x hx
  have hsrc := plusIslandTableI_leaf_source hsh he
  have hl2 : (portWordAt ws x.2.1).length = (portWordAt ws x.2.2).length + 2 := by rw [hsrc]; simp
  refine ⟨hl2, hZ, fun j hj h => ?_⟩
  have : ((portWordAt ws x.2.1).map (plusLo X (𝐑) (𝐱)))[j + 1] =
      plusLo X (𝐑) (𝐱) ((portWordAt ws x.2.2)[j]'hj) := by
    simp only [List.getElem_map]
    congr 1
    simp only [hsrc, List.singleton_append, List.getElem_cons_succ]
    exact List.getElem_append_left hj
  rw [this]
  exact hZ _ (List.getElem_mem hj)

/-- **The tables of the private expression at the kit pass their letters unsummed or summed alike** (`CrossMask`): a
leaf passes the letter `j` of its target from the letter `j + 1` of its source `[Aᵛ] Z [A]`, the same letter. -/
theorem privCrossMask_kit (rail : Letter → Bool) (ws : WordProgram) (c : CExpr (plusRD X (𝐑) (𝐱)).signature)
    {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws c = some (E, ps)) :
    CrossMask (plusSm X (𝐑) (𝐱)) (𝐗) ws (privPasses X (𝐑) (coreLeafL (𝐤)) ws) c := by
  refine privCrossMask (isl := kitIslandTableI X B V) ws (coreLeafL (𝐤)) coreLeafL_trLabel
    (fun l s t e hlf he => ?_) c hE
  intro j hj hp
  rcases hp with hp | ⟨-, -, hcont⟩
  · exact absurd hp.1 (coreLeafL_ne_trLabel l hlf)
  · obtain ⟨sh, hsh⟩ := exists_dl_of_coreLeafL hlf
    have hsrc := plusIslandTableI_leaf_source hsh (show plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) =
      some e from he)
    rw [hcont, hsrc, List.singleton_append, List.getElem?_cons_succ, List.getElem?_append_left hj]

end Kit

end SymPlGH.Paper.Section14Record
