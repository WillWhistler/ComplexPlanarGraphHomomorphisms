module

public import SymPlGH.Paper.Section14RecordKitDetachedReadsKit
public import SymPlGH.Paper.Section14RecordDetachedSpec
public import SymPlGH.Paper.Section14RecordPlusValueTrees

/-!
# The tree of a detached tree in the catalogue is its vector on the wires

At the matrix of the datum the value of the tree of a detached tree from its root leg in the catalogue (`treeV`) is,
at every colour of the root, the vector on the wires of the tree of the diagram (`GTree.state` of `ctreeG`), on the
same string (`treeV_reads`): a crossing is the strip of the strand through its string, an equality tensor of three legs
the product of its two subtrees at the colour of the root, and a listed readout its decoder.

Section 14.10 ('The expansion of the closed diagram') and the proof of Lemma 14.22.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
  SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open scoped BigOperators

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
local notation "κR" => routeKeyData X (routeTyping X)
local notation "𝒞" => plusCatalogue X B V
local notation "ι" => (routeLetters X).K.complexEmbedding

set_option maxHeartbeats 1600000 in
/-- **A readout of the catalogue is a decoder of its side.** -/
theorem plusCatalogue_readout_decoder {s : Bool} {k : ℕ} {kk : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (𝒞).readout s k = some kk) : B.label s k ∈ (𝕋).decoders s := by
  have h' : keyAt X (routeTyping X) (kitExtra X B V) (readoutKey X B s k) [kitColour X s]
      (flatLetter B.wl (B.block s k, false)) = some kk := h
  unfold keyAt at h'
  split_ifs at h' with hk
  have hmem : readoutKey X B s k ∈ plusKeys (𝕋) (κR) (kitExtra X B V) := hk.1
  unfold plusKeys at hmem
  simp only [List.mem_append, or_assoc] at hmem
  obtain h | h | h | h | h := hmem
  · simp [readoutKey] at h
  · simp [readoutKey] at h
  · simp [readoutKey] at h
  · simp only [List.mem_flatMap] at h
    obtain ⟨k', -, hk'⟩ := h
    split at hk' <;> simp [readoutKey] at hk'
  unfold kitExtra at h
  simp only [List.mem_append, or_assoc] at h
  obtain h | h | h | h | h | h := h
  · simp [readoutKey, transportKey] at h
  · simp [readoutKey, closureKey, closureKeyU] at h
  · simp [readoutKey, entKeys] at h
  · simp [readoutKey, gatherKeys] at h
  · simp [readoutKey, unitKey] at h
  simp only [readoutKeys, List.mem_flatMap, List.mem_map] at h
  obtain ⟨s', -, d', hd', he⟩ := h
  unfold readoutKey at he
  simp only [PlusKey.flip.injEq] at he
  obtain ⟨hl, hw, -⟩ := he
  have hcol := congrArg List.getLast? hw
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some.injEq] at hcol
  have hss : s' = s := by
    by_contra hne
    have := routeStrands_ne X (routeTyping X)
    cases s <;> cases s' <;> simp_all [PhysicalLabels.strand, colourAt, colourLetter, kitColour]
  subst hss
  rw [← hl]
  exact B.labelMem s' d' hd'

/-- The absorbed strings of a readout leaf with one more crossing, at a node written `cat (cat _ z) x`. -/
theorem peel_succ_of_split (ws : WordProgram) {p d : ℕ} {xz : ℕ × ℕ} (h : readoutSplit ws p = some xz) :
    (peel ws p (d + 1)).1 = ws.word xz.1 :: (peel ws xz.2 d).1 := by
  unfold readoutSplit at h
  split at h
  · rename_i l x hp
    split at h
    · rename_i y z hl
      obtain rfl := Option.some.inj h
      rw [peel.eq_2]
      simp only [nodeAt, hp, hl]
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The letters of a spelled string are old letters. -/
theorem flatW_old (W : Word) : ∀ a ∈ (𝒞).flatW W, a.1 ∈ (𝕋).oldLetters := by
  intro a ha
  simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
  obtain ⟨b, -, hb⟩ := ha
  exact flatLetter_old X B b a hb

theorem flatW_expand (W : Word) : (𝒞).flatW W = expandW B.wl W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
      simp only [PlusCatalogue.flatW, List.flatMap_cons] at ih ⊢
      rw [ih]
      obtain ⟨c, o⟩ := a
      cases o <;> rfl

/-- **A listed readout with its absorbed crossings is the vector of its tree on the wires.** -/
theorem readoutV_reads (ws : WordProgram) (s : Bool) (k : ℕ) : ∀ (d p : ℕ) (v : NVal),
    (𝒞).readoutV (𝕋).alphabet.dim ws s k d p = some v → ∀ (nm : Naming) (key start len : ℕ),
      v.src = [kitColour X s] ∧ v.tgt = (ctreeG B s (readoutC nm key k (peel ws p d).1 start len)).word ∧
      ∀ u c, Valid (𝕋).alphabet.dim v.tgt u → c < (𝕋).q →
        v.f u [c] = ι ((ctreeG B s (readoutC nm key k (peel ws p d).1 start len)).state (𝕋) s u c)
  | 0, p, v, hv, nm, key, start, len => by
      simp only [PlusCatalogue.readoutV, Option.map_eq_some_iff] at hv
      obtain ⟨kk, hkk, rfl⟩ := hv
      have hdec := plusCatalogue_readout_decoder X B V hkk
      have hr := reading_readoutF X B V s k hkk
      have hwl : (𝒞).wl ((𝒞).readoutWire s k) = B.wl (B.block s k) := by
        show flatLetter B.wl (B.block s k, false) = _
        simp [flatLetter]
      refine ⟨rfl, ?_, fun u c vu hc => ?_⟩
      · show (𝒞).wl ((𝒞).readoutWire s k) = _
        rw [hwl]
        rfl
      · have hdA : (𝕋).alphabet.dim (kitColour X s).1 = (𝕋).q := (𝕋).dim_strand s
        have vu' : Valid (𝕋).alphabet.dim (flatLetter B.wl (B.block s k, false)) u := vu
        have vc : Valid (𝕋).alphabet.dim [kitColour X s] [c] :=
          List.Forall₂.cons (by rw [hdA]; exact hc) List.Forall₂.nil
        have e := hr.2.2 u [c] vu' vc
        refine e.trans ?_
        show ι ((𝕋).alphabet.coupon (B.label s k) [] (B.wl (B.block s k) ++ [kitColour X s]) (u ++ [c]) []) =
          ι ((𝕋).old.coupon (B.label s k) [] (B.wl (B.block s k) ++ [((𝕋).L.strand s, false)]) (u ++ [c]) [])
        rw [(𝕋).alphabet_coupon_decoder hdec]
        rfl
  | d + 1, p, v, hv, nm, key, start, len => by
      simp only [PlusCatalogue.readoutV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
      obtain ⟨xz, hxz, inner, hin, rfl⟩ := hv
      rw [peel_succ_of_split ws hxz]
      obtain ⟨hs, ht, hf⟩ := readoutV_reads ws s k d xz.2 inner hin nm key (start + (ws.word xz.1).length)
        (len - 2 * (ws.word xz.1).length)
      have hY : WordNode.dualWord (expandW B.wl (ws.word xz.1)) = WordNode.dualWord ((𝒞).flatW (ws.word xz.1)) := by
        rw [flatW_expand]
      have hYd : WordNode.dualWord (WordNode.dualWord ((𝒞).flatW (ws.word xz.1))) = (𝒞).flatW (ws.word xz.1) :=
        dualWord_dualWord_t _
      refine ⟨by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, plusCatalogue_colourLetter], ?_,
        fun u c vu hc => ?_⟩
      · show WordNode.dualWord ((𝒞).flatW (ws.word xz.1)) ++ (inner.tgt ++ (𝒞).flatW (ws.word xz.1)) = _
        simp only [readoutC, ctreeG, GTree.word]
        rw [ht, hY, hYd]
      · change Valid (𝕋).alphabet.dim (WordNode.dualWord ((𝒞).flatW (ws.word xz.1)) ++
          (inner.tgt ++ (𝒞).flatW (ws.word xz.1))) u at vu
        obtain ⟨u1, u23, rfl, vu1, vu23⟩ := valid_append_iff.mp vu
        obtain ⟨u2, u3, rfl, vu2, vu3⟩ := valid_append_iff.mp vu23
        have hold := kitOld_dualWord X (flatW_old X B V (ws.word xz.1))
        rw [crossShape_f X B V s hold hYd inner hs vu1 vu2 vu3 hc]
        simp only [readoutC, ctreeG, GTree.state, ReplayTable.stripLeg]
        rw [hY]
        have l1 : u1.length = (WordNode.dualWord ((𝒞).flatW (ws.word xz.1))).length := valid_length vu1
        have l3 : u3.length = (WordNode.dualWord ((𝒞).flatW (ws.word xz.1))).length := by
          rw [valid_length vu3, SymPlGH.Record.Direct.length_dualWord]
        obtain ⟨e1, e2, e3⟩ := strip_parts u1 u2 u3 l1 l3
        rw [e1, e2, e3, map_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_mul, hf u2 v.val vu2 v.isLt]

/-- The value of the crossing node of the catalogue at an index list of its three parts, as the strip of the strand
through the string of the node. -/
theorem crossNode_value (s : Bool) {Yw Ydw : Word} (hold : ∀ a ∈ Yw, a.1 ∈ (𝕋).oldLetters)
    (hYd : WordNode.dualWord Yw = Ydw) (cj : NVal) (hcs : cj.src = [kitColour X s]) (g : GTree)
    (hcf : ∀ u c, Valid (𝕋).alphabet.dim cj.tgt u → c < (𝕋).q → cj.f u [c] = ι (g.state (𝕋) s u c))
    {u : List ℕ} {c : ℕ} (vu : Valid (𝕋).alphabet.dim (Yw ++ (cj.tgt ++ Ydw)) u) (hc : c < (𝕋).q) :
    (NVal.comp (𝕋).alphabet.dim (NVal.tensor (NVal.idOn [(𝒞).colourLetter s false]) (NVal.cupOf Yw))
      (NVal.comp (𝕋).alphabet.dim (NVal.tensor ((𝒞).crossRightV (𝕋).alphabet.dim s false [Yw]) (NVal.idOn Ydw))
        (NVal.tensor (NVal.idOn Yw) (NVal.tensor cj (NVal.idOn Ydw))))).f u [c] =
      ι ((GTree.strip Yw g).state (𝕋) s u c) := by
  obtain ⟨u1, u23, rfl, vu1, vu23⟩ := valid_append_iff.mp vu
  obtain ⟨u2, u3, rfl, vu2, vu3⟩ := valid_append_iff.mp vu23
  rw [crossShape_f X B V s hold hYd cj hcs vu1 vu2 vu3 hc]
  simp only [GTree.state, ReplayTable.stripLeg]
  have l1 : u1.length = Yw.length := valid_length vu1
  have l3 : u3.length = Yw.length := by
    rw [valid_length vu3, ← hYd, SymPlGH.Record.Direct.length_dualWord]
  obtain ⟨e1, e2, e3⟩ := strip_parts u1 u2 u3 l1 l3
  rw [e1, e2, e3, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul, hcf u2 v.val vu2 v.isLt]

mutual
/-- **The tree of a detached tree in the catalogue is its vector on the wires**: from the colour wire of its side, on
the contour string of the tree on the wires, at every colour of the root. -/
theorem treeV_reads (ws : WordProgram) (s : Bool) : ∀ (t : RTree) (tm : NVal),
    (𝒞).treeV (𝕋).alphabet.dim ws s t = some tm →
      tm.src = [kitColour X s] ∧ tm.tgt = (ctreeG B s (t.toCTree ws nm0)).word ∧
      ∀ u c, Valid (𝕋).alphabet.dim tm.tgt u → c < (𝕋).q →
        tm.f u [c] = ι ((ctreeG B s (t.toCTree ws nm0)).state (𝕋) s u c)
  | .equality cs, tm, h => by
      simp only [PlusCatalogue.treeV] at h
      obtain ⟨hs, hacc⟩ := forestV_reads ws s cs tm h
      obtain ⟨hw, hv⟩ := hacc .unit
      simp only [RTree.toCTree, ctreeG]
      refine ⟨hs, by rw [hw]; simp [GTree.word], fun u c vu hc => ?_⟩
      have e := hv u [] c vu hc
      simp only [List.append_nil, GTree.state, map_one, mul_one] at e
      exact e.symm
  | .crossing key p inv cc, tm, h => by
      simp only [PlusCatalogue.treeV, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      obtain ⟨hs, ht, hf⟩ := treeV_reads ws s cc cj hcj
      have hY := flatW_old X B V (ws.word p)
      simp only [RTree.toCTree, ctreeG]
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte, crossWord]
        have hY' : WordNode.dualWord (expandW B.wl (ws.word p)) = WordNode.dualWord ((𝒞).flatW (ws.word p)) := by
          rw [flatW_expand]
        rw [hY']
        refine ⟨by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, plusCatalogue_colourLetter], ?_,
          fun u c vu hc => ?_⟩
        · show WordNode.dualWord ((𝒞).flatW (ws.word p)) ++ (cj.tgt ++ (𝒞).flatW (ws.word p)) = _
          simp only [GTree.word]
          rw [ht, dualWord_dualWord_t]
        · exact crossNode_value X B V s (kitOld_dualWord X hY) (dualWord_dualWord_t _) cj hs _ hf vu hc
      · simp only [↓reduceIte, crossWord]
        have hY' : WordNode.dualWord (expandW B.wl (WordNode.dualWord (ws.word p))) = (𝒞).flatW (ws.word p) := by
          rw [Section14RecordKit.expandW_dualWord, dualWord_dualWord_t, flatW_expand]
        rw [hY']
        refine ⟨by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, plusCatalogue_colourLetter], ?_,
          fun u c vu hc => ?_⟩
        · show (𝒞).flatW (ws.word p) ++ (cj.tgt ++ WordNode.dualWord ((𝒞).flatW (ws.word p))) = _
          simp only [GTree.word]
          rw [ht]
        · exact crossNode_value X B V s hY rfl cj hs _ hf vu hc
  | .readout key k p d, tm, h => by
      simp only [PlusCatalogue.treeV] at h
      simp only [RTree.toCTree]
      exact readoutV_reads X B V ws s k d p tm h nm0 key 0 (ws.word p).length
  | .corner _, tm, h => by simp [PlusCatalogue.treeV] at h

/-- The forest form: the further legs of an equality tensor, in front of a tree `acc`. -/
theorem forestV_reads (ws : WordProgram) (s : Bool) : ∀ (cs : RForest) (fv : NVal),
    (𝒞).forestV (𝕋).alphabet.dim ws s cs = some fv →
      fv.src = [kitColour X s] ∧ ∀ acc : GTree, (cforestG B s (cs.toCForest ws nm0) acc).word = fv.tgt ++ acc.word ∧
        ∀ u w c, Valid (𝕋).alphabet.dim fv.tgt u → c < (𝕋).q →
          ι ((cforestG B s (cs.toCForest ws nm0) acc).state (𝕋) s (u ++ w) c) = fv.f u [c] * ι (acc.state (𝕋) s w c)
  | .nil, fv, h => by simp [PlusCatalogue.forestV] at h
  | .cons t .nil, fv, h => by
      simp only [PlusCatalogue.forestV] at h
      obtain ⟨hs, ht, hf⟩ := treeV_reads ws s t fv h
      refine ⟨hs, fun acc => ⟨?_, fun u w c vu hc => ?_⟩⟩
      · simp only [RForest.toCForest, cforestG, GTree.word]
        rw [ht]
      · have lu : u.length = (ctreeG B s (t.toCTree ws nm0)).word.length := by rw [← ht]; exact valid_length vu
        simp only [RForest.toCForest, cforestG, GTree.state, List.take_left' lu, List.drop_left' lu, map_mul]
        rw [hf u c vu hc]
  | .cons t (.cons t' rest), fv, h => by
      simp only [PlusCatalogue.forestV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨kd, hkd, tj, htj, rj, hrj, rfl⟩ := h
      obtain ⟨hts, htt, htf⟩ := treeV_reads ws s t tj htj
      obtain ⟨hrs, hracc⟩ := forestV_reads ws s (.cons t' rest) rj hrj
      have hdup := reading_eqDup X B V s (k := kd) hkd
      refine ⟨rfl, fun acc => ?_⟩
      obtain ⟨hw, hv⟩ := hracc (.prod (ctreeG B s (t.toCTree ws nm0)) acc)
      refine ⟨?_, fun u w c vu hc => ?_⟩
      · simp only [RForest.toCForest, cforestG] at hw ⊢
        rw [hw]
        simp only [GTree.word, NVal.comp, NVal.tensor, htt, List.append_assoc]
      · change Valid (𝕋).alphabet.dim (rj.tgt ++ tj.tgt) u at vu
        obtain ⟨ur, ut, rfl, vur, vut⟩ := valid_append_iff.mp vu
        have lut : ut.length = (ctreeG B s (t.toCTree ws nm0)).word.length := by rw [← htt]; exact valid_length vut
        have lur : ur.length = rj.tgt.length := valid_length vur
        simp only [RForest.toCForest, cforestG] at hv ⊢
        rw [List.append_assoc, hv ur (ut ++ w) c vur hc]
        simp only [GTree.state, List.take_left' lut, List.drop_left' lut, map_mul]
        rw [← htf ut c vut hc]
        have hdA : (𝕋).alphabet.dim (kitColour X s).1 = (𝕋).q := (𝕋).dim_strand s
        have vcc : Valid (𝕋).alphabet.dim [kitColour X s, kitColour X s] [c, c] :=
          List.Forall₂.cons (by rw [hdA]; exact hc) (List.Forall₂.cons (by rw [hdA]; exact hc) List.Forall₂.nil)
        have vc : Valid (𝕋).alphabet.dim [kitColour X s] [c] :=
          List.Forall₂.cons (by rw [hdA]; exact hc) List.Forall₂.nil
        rw [NVal.comp_f_plus (𝕋).alphabet.dim (by simp [couponVal, NVal.tensor, hrs, hts, plusCatalogue_colourLetter])]
        show _ = sumOver (𝕋).alphabet.dim [kitColour X s, kitColour X s] (fun m =>
          (NVal.tensor rj tj).f (ur ++ ut) m * (couponVal kd [kitColour X s] [kitColour X s, kitColour X s]).f m [c]) *
            _
        rw [sumOver_congr (𝕋).alphabet.dim _ fun m vm => by rw [hdup.2.2 m [c] vm vc]]
        simp only [show ([c] ++ [c] : List ℕ) = [c, c] from rfl]
        rw [sumOver_congr (𝕋).alphabet.dim _ fun m _ => (show (NVal.tensor rj tj).f (ur ++ ut) m *
          (if m = [c, c] then (1 : ℂ) else 0) = (NVal.tensor rj tj).f (ur ++ ut) m * (if m = [c, c] then 1 else 0) from rfl),
          sumOver_delta_r (𝕋).alphabet.dim _ [c, c] vcc]
        simp only [NVal.tensor_f, List.take_left' lur, List.drop_left' lur, hrs]
        simp only [List.length_singleton, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
        ring
end

end SymPlGH.Paper.Section14Record
