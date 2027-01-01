module

public import SymPlGH.Paper.Section14RecordPlusEvalKit
public import SymPlGH.Paper.Section14RecordPlusCovered
public import SymPlGH.Paper.Section14RecordPlusEvalIsland

/-!
# The island core of a covered detached tree exists (Section 14.10)

The enlarged recursion of a tree of the strand (`islandBody`) exists exactly when the tree has a live leaf
(`GTree.Live`): a listed readout whose decoder coupon exists, below strips and on one side of every product
(`isSome_islandBody_iff`). At the kit a listed readout of the catalogue has its decoder coupon (`kitDec_isSome`): its
label is a decoder of the route, at a key of the route from the empty word (`routeDecoder_key`). The tree of the strand
of a covered detached tree has a live leaf (`live_detachedG`), so its island core exists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
  SymPlGH.Decision.Even.Exist SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Open

/-- **A live tree**: a listed readout whose label passes `p`, below strips and on one side of every product. -/
def GTree.Live (p : ℕ → Prop) : GTree → Prop
  | .unit => False
  | .prod a b => a.Live p ∨ b.Live p
  | .strip _ c => c.Live p
  | .dec l _ => p l

section Body

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S)

/-- **The enlarged recursion of a tree exists exactly when the tree is live** at the decoder coupons. -/
theorem isSome_islandBody_iff : ∀ (g : GTree) (k : ℕ),
    (islandBody I g k).isSome ↔ g.Live fun l => (I.dec l).isSome
  | .unit, _ => by simp [islandBody, GTree.Live]
  | .prod a b, k => by
      have ha := isSome_islandBody_iff a k
      have hb := isSome_islandBody_iff b (k + a.islandWords)
      unfold islandBody
      simp only [GTree.Live]
      cases h₁ : islandBody I a k <;> cases h₂ : islandBody I b (k + a.islandWords) <;>
        simp_all
  | .strip Y c, k => by
      have hc := isSome_islandBody_iff c (k + 3)
      simp only [islandBody, Option.isSome_map, GTree.Live]
      exact hc
  | .dec l Z, k => by
      simp only [islandBody, Option.isSome_map, GTree.Live]

end Body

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

/-- **A decoder of the route has a key from the empty word**: the occurrence of its label on its
type. -/
theorem routeDecoder_key {s : Bool} {l : ℕ} (hl : l ∈ (𝕋).decoders s) :
    ∃ v, CouponKey.occ l [] v ∈ (κR).keys (T := 𝕋) := by
  have hdec : l ∈ decoderLabels (𝕋) := by
    cases s
    · exact List.mem_append_left _ hl
    · exact List.mem_append_right _ hl
  have hold : l ∉ (𝕋).oldLabels := TableLabel.not_mem_numbersWhere_of (EvenTableInputs.decoder_not_old) hl
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  have hne : ∃ v, (([] : Word), v) ∈ (routeTableInputs X).decoderTypes (EvenTableInputs.labelNumber x) := by
    cases x <;> simp only [TableLabel.IsDecoder, Bool.false_eq_true, reduceCtorEq] at hx
    · exact ⟨_, by rw [(routeTableInputs X).decoderTypes_fieldDecoder]; exact List.mem_singleton_self _⟩
    · exact ⟨_, by rw [(routeTableInputs X).decoderTypes_vacuumDecoder]; exact List.mem_singleton_self _⟩
    · exact ⟨_, by rw [(routeTableInputs X).decoderTypes_unitDecoder]; exact List.mem_singleton_self _⟩
  obtain ⟨v, hv⟩ := hne
  refine ⟨v, ?_⟩
  rw [mem_keys_occ]
  refine ⟨Or.inr (List.mem_append_left _ (List.mem_append_right _ hdec)), ?_⟩
  unfold routeTypes
  rw [ite_eq_right hold]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  unfold decoderTypesAt
  rw [ite_eq_left hdec]
  exact hv

variable (B : KitBlocks X) (V : KitBanks B)

/-- **A decoder of the route has its decoder coupon at the kit.** -/
theorem kitDec_isSome_of_decoder {s : Bool} {l : ℕ} (hl : l ∈ (𝕋).decoders s) : (kitDec X B V l).isSome := by
  obtain ⟨v, hv⟩ := routeDecoder_key X hl
  unfold kitDec
  obtain ⟨key, hkey⟩ : ∃ key, kitDecKey X l = some key := by
    unfold kitDecKey
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, hv, ?_⟩)
    simp
  rw [hkey, Option.bind_some]
  exact oldAt_isSome X (routeTyping X) (kitExtra X B V) (List.mem_of_find?_eq_some hkey) rfl

set_option maxHeartbeats 2000000 in
/-- **The readout of a listed readout of the catalogue has its decoder coupon at the kit.** -/
theorem kitDec_isSome (s : Bool) (k : ℕ) (h : ((plusCatalogue X B V).readout s k).isSome) :
    (kitDec X B V (B.label s k)).isSome := by
  obtain ⟨kk, hk⟩ := Option.isSome_iff_exists.mp h
  change keyAt X (routeTyping X) (kitExtra X B V) (readoutKey X B s k) _ _ = some kk at hk
  unfold keyAt at hk
  split_ifs at hk with hm
  have hmem := hm.1
  simp only [plusKeysAt, plusKeys, kitExtra, readoutKeys, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, readoutKey, transportKey, closureKey, closureKeyU, entKeys, entKey,
    gatherKeys, gatherKey, unitKey, reduceCtorEq, false_or, or_false, List.not_mem_nil, exists_false,
    and_false] at hmem
  rcases hmem with ⟨a, -, ha⟩ | ⟨s', -, d, hd, he⟩
  · exfalso
    split at ha
    · simp only [List.mem_flatMap, List.mem_map, reduceCtorEq, and_false, exists_false] at ha
    · exact List.not_mem_nil ha
  · injection he with hl
    rw [← hl]
    exact kitDec_isSome_of_decoder X B V (B.labelMem s' d hd)


section Trees

variable (B : KitBlocks X) (s : Bool) (p : ℕ → Prop)

theorem live_cforestG_of_acc : ∀ (F : CForest) {acc : GTree}, acc.Live p → (cforestG B s F acc).Live p
  | .nil, _, h => h
  | .cons _ rest, _, h => live_cforestG_of_acc rest (Or.inr h)

theorem live_readoutC (nm : Naming) (key k : ℕ) (hk : p (B.label s k)) :
    ∀ (Ws : List Word) (start len : ℕ), (ctreeG B s (readoutC nm key k Ws start len)).Live p
  | [], _, _ => hk
  | _ :: Ws, _, _ => live_readoutC nm key k hk Ws _ _

variable {B} {V : KitBanks B}

theorem readout_isSome_of_covered (ws : WordProgram) (k : ℕ) :
    ∀ (d node : ℕ), (plusCatalogue X B V).ReadoutCovered ws s k d node → ((plusCatalogue X B V).readout s k).isSome
  | 0, _, h => h.1
  | d + 1, _, h => by
      obtain ⟨_, z, -, -, -, hz⟩ := h
      exact readout_isSome_of_covered ws k d z hz

variable (V) (ws : WordProgram) (nm : Naming)

mutual
/-- **The tree of the strand of a covered tree is live** at the decoder coupons of the kit. -/
theorem live_ctreeG : ∀ (t : RTree), (plusCatalogue X B V).TreeCovered ws s t →
    (ctreeG B s (t.toCTree ws nm)).Live fun l => (kitDec X B V l).isSome
  | .equality cs, h => live_cforestG cs h .unit
  | .crossing _ _ _ c, h => live_ctreeG c h.2
  | .readout _ k node d, h =>
      live_readoutC X B s _ nm _ k (kitDec_isSome X B V s k (readout_isSome_of_covered X s ws k d node h.2)) _ _ _
  | .corner _, h => h.elim

theorem live_cforestG : ∀ (cs : RForest), (plusCatalogue X B V).ForestCovered ws s cs → ∀ acc : GTree,
    (cforestG B s (cs.toCForest ws nm) acc).Live fun l => (kitDec X B V l).isSome
  | .nil, h, _ => h.elim
  | .cons t .nil, h, acc =>
      live_cforestG_of_acc X B s _ (RForest.nil.toCForest ws nm) (Or.inl (live_ctreeG t h))
  | .cons t (.cons t' rest), h, acc =>
      live_cforestG_of_acc X B s _ ((RForest.cons t' rest).toCForest ws nm) (Or.inl (live_ctreeG t h.2.1))
end

end Trees

/-- **The island core of a covered detached tree exists at the kit**: its tree of the strand is live at the decoder
coupons. -/
theorem isSome_islandBody_detachedG {n : ℕ} {S : CouponSignature n} (I : IslandPorts S) (s : Bool) (t : RTree)
    (ws : WordProgram) (hI : ∀ l, (I.dec l).isSome = (kitDec X (routeBlocks X) (routeBanks X) l).isSome)
    (hcov : (plusCatalogue X (routeBlocks X) (routeBanks X)).TreeCovered ws s t) (k : ℕ) :
    (islandBody I (detachedG X s t ws) k).isSome := by
  rw [isSome_islandBody_iff]
  have h := live_ctreeG X s (routeBanks X) ws nm0 t hcov
  simp only [hI]
  exact h

end Kit

end SymPlGH.Paper.Section14Record
