module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxCups
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxValue
public import SymPlGH.Paper.Section14RecordNormSpec
public import SymPlGH.Paper.Section14RecordMoveShadedString
public import SymPlGH.Paper.Section14RecordMoveWLPItems
public import SymPlGH.Paper.Section14RecordMoveShadedExtends
public import SymPlGH.Paper.Section14RecordMoveM2InvKeys

/-!
# The box of a closed tree with the cups of its removed crossings (Lemma 14.22, proof of Lemma 14.23)

A closed tree `t₀` of a record is put in normal form; the box of the normal form, with the cups of the crossings that
the normal form removed given back (`slStubCups`), has at the legs of the contour of `t₀` read in the opposite order
the value of the closed tree `t₀` (`closed_box_cups`): the box has the value of the normal form (Lemma 14.22 on
records), which agrees with `t₀` with its crossings on legs that end nowhere removed, and the cups are the tensors of
the removed crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Index lists item by item -/

theorem valid_append_iff_sl (dim : ℕ → ℕ) : ∀ {W₁ W₂ : Word} {l₁ l₂ : List ℕ}, W₁.length = l₁.length →
    (Valid dim (W₁ ++ W₂) (l₁ ++ l₂) ↔ Valid dim W₁ l₁ ∧ Valid dim W₂ l₂)
  | [], _, [], _, _ => by simp [Valid]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | a :: W₁, W₂, i :: l₁, l₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := valid_append_iff_sl dim (W₂ := W₂) (l₂ := l₂) h
    simp only [Valid, List.cons_append, List.forall₂_cons] at ih ⊢
    rw [ih]
    tauto

/-- **Every item reads its string**: the legs of each item of a list with entries of a contour, labelled by `ℓ`,
are an index list of the string of its entry. -/
def ZValid (dim : ℕ → ℕ) (ws : WordProgram) (nm : Naming) (ℓ : ℕ → ℕ) (Z : List (RItem × (ℕ × Bool))) : Prop :=
  ∀ z ∈ Z, Valid dim (crossWord ws z.2.1 z.2.2) ((z.1.legs ws nm).map ℓ)

theorem valid_iff_zvalid (dim : ℕ → ℕ) (ws : WordProgram) (nm : Naming) (ℓ : ℕ → ℕ) :
    ∀ Z : List (RItem × (ℕ × Bool)), ZAligned Z →
      (Valid dim (itemsString ws (Z.map Prod.snd)) ((readingLegs ws nm (Z.map Prod.fst)).map ℓ) ↔
        ZValid dim ws nm ℓ Z)
  | [], _ => by simp [Valid, ZValid, itemsString, readingLegs]
  | z :: Z, h => by
    have ih := valid_iff_zvalid dim ws nm ℓ Z fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hz := h z List.mem_cons_self
    have hl : (crossWord ws z.2.1 z.2.2).length = ((z.1.legs ws nm).map ℓ).length := by
      simp [RItem.legs, length_names, length_crossWord_dead, hz]
    simp only [List.map_cons, itemsString, List.flatMap_cons, readingLegs, List.map_append] at ih ⊢
    rw [valid_append_iff_sl dim hl, ih]
    simp [ZValid]

/-! ## What peeling keeps -/

theorem Peel.sub {ws : WordProgram} {nm : Naming} {I J : List (RItem × (ℕ × Bool))}
    {T : List ((ℕ × ℕ × Bool) × ℕ)} (h : Peel ws nm I T J) :
    (∀ z ∈ J, z ∈ I) ∧ ∀ y ∈ T, (nearItem y.1, (y.1.2.1, !y.1.2.2)) ∈ I ∧ (farItem y.1, (y.1.2.1, y.1.2.2)) ∈ I := by
  induction h with
  | nil I => exact ⟨fun z hz => hz, by simp⟩
  | @cons I A B J T x k hI _ _ ih =>
    subst hI
    have sub : ∀ z ∈ A ++ B, z ∈ A ++ [(nearItem x, (x.2.1, !x.2.2)), (farItem x, (x.2.1, x.2.2))] ++ B := by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    refine ⟨fun z hz => sub z (ih.1 z hz), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨by simp, by simp⟩
    · exact ⟨sub _ (ih.2 y hy).1, sub _ (ih.2 y hy).2⟩

/-! ## Removed crossings and readout leaves under `clearStubs` -/

mutual
theorem RTree.deadCross_node {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ x ∈ t.deadCross, x.2.1 < b
  | .equality cs, h => RForest.deadCross_node cs h
  | .crossing key p inv c, h => by
    intro x hx
    simp only [RTree.deadCross, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.deadCross_node c h.2 x hx
    · split at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact h.1
      · simp at hx
  | .readout _ _ _ _, _ => by simp [RTree.deadCross]
  | .corner _, _ => by simp [RTree.deadCross]

theorem RForest.deadCross_node {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ x ∈ cs.deadCross, x.2.1 < b
  | .nil, _ => by simp [RForest.deadCross]
  | .cons t rest, h => by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact RTree.deadCross_node t h.1 x hx
    · exact RForest.deadCross_node rest h.2 x hx
end

mutual
theorem RTree.readoutsFit_clearStubs {ws : WordProgram} : ∀ t : RTree, t.ReadoutsFit ws → t.clearStubs.ReadoutsFit ws
  | .equality cs, h => RForest.readoutsFit_clearStubs cs h
  | .crossing _ _ _ c, h => by
    simp only [RTree.clearStubs]
    split
    · exact trivial
    · exact RTree.readoutsFit_clearStubs c h
  | .readout _ _ _ _, h => h
  | .corner _, h => h

theorem RForest.readoutsFit_clearStubs {ws : WordProgram} :
    ∀ cs : RForest, RTree.ReadoutsFit ws (.equality cs) → RTree.ReadoutsFit ws (.equality cs.clearStubs)
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.readoutsFit_clearStubs t h.1, RForest.readoutsFit_clearStubs rest h.2⟩
end

mutual
theorem RTree.readoutWords_clearStubs {K : StrandKit} {ws : WordProgram} {nm : Naming} :
    ∀ t : RTree, t.ReadoutWords K ws nm → t.clearStubs.ReadoutWords K ws nm
  | .equality cs, h => RForest.readoutWords_clearStubs cs h
  | .crossing _ _ _ c, h => by
    simp only [RTree.clearStubs]
    split
    · exact trivial
    · exact RTree.readoutWords_clearStubs c h
  | .readout _ _ _ _, h => h
  | .corner _, h => h

theorem RForest.readoutWords_clearStubs {K : StrandKit} {ws : WordProgram} {nm : Naming} :
    ∀ cs : RForest, RTree.ReadoutWords K ws nm (.equality cs) → RTree.ReadoutWords K ws nm (.equality cs.clearStubs)
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.readoutWords_clearStubs t h.1, RForest.readoutWords_clearStubs rest h.2⟩
end

/-! ## The normal form against the tree with its removed crossings cleared -/

section Norm

variable (Kt : OpenKit) (s : Bool)

/-- **The normal form of a closed tree, on an extension of its program and under a naming that agrees with the
naming of its steps below its next fresh key, agrees with the tree with its crossings on legs that end nowhere
removed**; the naming agrees with the old one on the keys of the tree, and the tree stands for the same tree of the
diagram. -/
theorem norm_agrees_ext {t₀ : RTree} {σ : WordProgram × ℕ} (hBσ : Backward σ.1) (hb₀ : t₀.NodesBelow σ.1.length)
    (hk₀ : ∀ κ ∈ t₀.keys, κ < σ.2) (hf₀ : t₀.ReadoutsFit σ.1) (nm₀ : Naming) (m : WordProgram) (nm' : Naming)
    (hnm : ∀ κ < (t₀.norm σ).2.1.2, nm' κ = normNaming (t₀.norm σ).2.2 nm₀ κ) :
    CTree.Agrees Kt s ((t₀.norm σ).1.toCTree ((t₀.norm σ).2.1.1 ++ m) nm')
        (t₀.clearStubs.toCTree ((t₀.norm σ).2.1.1 ++ m) nm') ∧
      (∀ κ < σ.2, nm' κ = nm₀ κ) ∧
      t₀.toCTree ((t₀.norm σ).2.1.1 ++ m) nm' = t₀.toCTree σ.1 nm₀ ∧
      t₀.clearStubs.toCTree ((t₀.norm σ).2.1.1 ++ m) nm' = t₀.clearStubs.toCTree σ.1 nm₀ := by
  obtain ⟨hok, hb', hk', -, hag⟩ := RTree.norm_spec Kt s t₀ σ hBσ hb₀ hk₀ hf₀
  obtain ⟨m₀, hm₀⟩ := hok.grow
  have E1 : (t₀.norm σ).1.toCTree ((t₀.norm σ).2.1.1 ++ m) nm' =
      (t₀.norm σ).1.toCTree (t₀.norm σ).2.1.1 (normNaming (t₀.norm σ).2.2 nm₀) :=
    RTree.toCTree_append _ m hok.backward _ nm' _ hb' fun κ hκ _ _ => by rw [hnm κ (hk' κ hκ)]
  have hnm₀ : ∀ κ < σ.2, nm' κ = nm₀ κ := by
    intro κ h
    rw [hnm κ (lt_of_lt_of_le h hok.keys), hok.naming nm₀ κ (Or.inl h)]
  have E2 : ∀ t : RTree, t.NodesBelow σ.1.length → (∀ κ ∈ t.keys, κ < σ.2) →
      t.toCTree ((t₀.norm σ).2.1.1 ++ m) nm' = t.toCTree σ.1 nm₀ := by
    intro t hb hk
    rw [hm₀, List.append_assoc]
    exact RTree.toCTree_append _ _ hBσ nm₀ nm' t hb fun κ hκ _ _ => by rw [hnm₀ κ (hk κ hκ)]
  have E3 := E2 t₀.clearStubs (RTree.nodesBelow_clearStubs t₀ hb₀)
    fun κ hκ => hk₀ κ (RTree.keys_clearStubs t₀ hκ)
  refine ⟨?_, hnm₀, E2 t₀ hb₀ hk₀, E3⟩
  rw [E1, E3]
  exact hag nm₀

end Norm

/-! ## The items of the string of a closed tree -/

mutual
theorem RTree.items_of_leaves (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, (t.toCTree ws nm).leaves = [] → t.items = some (t.contour.map fun x => Item.node x.1 x.2)
  | .equality cs, h => RForest.items_of_leaves ws nm cs h
  | .crossing key p inv c, h => by
    have ih := RTree.items_of_leaves ws nm c (by simpa [RTree.toCTree, CTree.leaves] using h)
    simp only [RTree.items, ih, Option.map_some, RTree.contour, List.map_cons, List.map_append, List.map_nil]
    cases inv <;> rfl
  | .readout _ _ _ _, _ => rfl
  | .corner _, h => by simp [RTree.toCTree, CTree.leaves] at h

theorem RForest.items_of_leaves (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, (RTree.equality cs |>.toCTree ws nm).leaves = [] →
      cs.items = some (cs.contour.map fun x => Item.node x.1 x.2)
  | .nil, _ => rfl
  | .cons t rest, h => by
    have h' : (t.toCTree ws nm).leaves = [] ∧ (RTree.equality rest |>.toCTree ws nm).leaves = [] := by
      simpa [RTree.toCTree, RForest.toCForest, CTree.leaves, CForest.leaves] using h
    simp only [RForest.items, RTree.items_of_leaves ws nm t h'.1, RForest.items_of_leaves ws nm rest h'.2,
      Option.bind_some, Option.map_some, RForest.contour, List.map_append]
end

theorem itemsWord_dual_contour (ws : WordProgram) (c : List (ℕ × Bool)) :
    itemsWord ws (dualItems (c.map fun x => Item.node x.1 x.2)) = WordNode.dualWord (itemsString ws c) := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    simp only [dualItems, List.map_cons, List.reverse_cons, List.map_append, itemsWord, List.flatMap_append,
      itemsString, List.flatMap_cons, dualWord_append_sl] at ih ⊢
    rw [ih]
    congr 1
    obtain ⟨p, b⟩ := x
    cases b <;> simp [Item.dual, Item.word, crossWord, dualWord_dualWord]

/-! ## The box of a closed tree is a base-vector form, and its cups fit -/

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}

/-- **The box of a closed tree is a base-vector form of the kit** (`DetachedBoxForm` on the record of one closed
tree): the wire `N` lies in the bank of the side, the map `φ_ψ` goes from the letter of `N` to the dual of the string
of the contour (when the readout leaves read the strings of their nodes), and the scaled map is natural and
generated. -/
theorem sl_box_form {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hBF : DetachedBoxForm K Kt letters decs test scale) (g : DartCode) (s : Bool) (t : RTree) {ws : WordProgram}
    (nm : Naming) (hB : Backward ws) (hw : ∀ p < ws.length, ws.word p ≠ []) (hn : t.VertexNormal)
    (hb : t.NodesBelow ws.length) (hf : t.ReadoutsFit ws) (hk : t.keys.Nodup) (hl : (t.toCTree ws nm).leaves = [])
    (hwf : (t.toCTree ws nm).WF (Kt.strand s) letters) (hd : (t.toCTree ws nm).DecsIn (decs s)) {N : ℕ}
    (hN : test (s, t, ws) = some N) :
    K.bank s (K.wire N) ∧ (K.detached t ws N).src = [K.wire N] ∧
      (t.ReadoutWords (Kt.strand s) ws nm → (K.detached t ws N).tgt = WordNode.dualWord (itemsString ws t.contour)) ∧
      NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t ws N)) ∧
      K.gen (K.detached t ws N).src (K.detached t ws N).tgt
        (NVal.smul (K.const (scale N)) (K.detached t ws N)).f := by
  have hrun := runInv_oneBox K g hB hw hn hb hf hk
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hBF s t (oneBoxRecord g ws t) nm hrun (oneBox_mem_trees g ws t) hl hwf hd N hN
  refine ⟨h₁, h₂, fun hr => ?_, h₄, h₅⟩
  have := h₃ _ (RTree.items_of_leaves ws nm t hl) hr
  simp only [oneBoxRecord] at this
  rw [this]
  exact itemsWord_dual_contour ws t.contour

/-- **The cups of the removed crossings fit the box and give back the dual of the contour**: for the normal form `t`
of a closed tree `t₀` whose contour is `V C`, with the crossings of the steps on the keys of `t₀` its removed
crossings, the cups `slStubCups` fit the dual of the string of the contour of `t`, and the string after them is
`C^∨ V^∨`, its first part `C^∨` having the letters of the contour of `t₀` less those of `V`. -/
theorem sl_stubCups_fit_tgt (s : Bool) {t₀ : RTree} {σ : WordProgram × ℕ} (hBσ : Backward σ.1)
    (hb₀ : t₀.NodesBelow σ.1.length) (hk₀ : ∀ κ ∈ t₀.keys, κ < σ.2) (hf₀ : t₀.ReadoutsFit σ.1)
    (hkn : t₀.keys.Nodup) (nm₀ : Naming) (m : WordProgram) (nm' : Naming)
    (hnm : ∀ κ < (t₀.norm σ).2.1.2, nm' κ = normNaming (t₀.norm σ).2.2 nm₀ κ)
    (hrw₀ : t₀.ReadoutWords (Kt.strand s) ((t₀.norm σ).2.1.1 ++ m) nm')
    (hrwu : (t₀.norm σ).1.ReadoutWords (Kt.strand s) ((t₀.norm σ).2.1.1 ++ m) nm')
    (stubs : List (ℕ × ℕ × Bool)) (hst : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    (V C : List (ℕ × Bool)) (hVC : t₀.contour = V ++ C) :
    let ws := (t₀.norm σ).2.1.1 ++ m
    SlCupsFit ws (slStubCups ws t₀ stubs) (WordNode.dualWord (itemsString ws (t₀.norm σ).1.contour)) ∧
      slCupTgt ws (slStubCups ws t₀ stubs) (WordNode.dualWord (itemsString ws (t₀.norm σ).1.contour)) =
        WordNode.dualWord (itemsString ws C) ++ WordNode.dualWord (itemsString ws V) ∧
      (WordNode.dualWord (itemsString ws C)).length = slLetters ws t₀.contour - slLetters ws V := by
  intro ws
  obtain ⟨hag, -, -, -⟩ := norm_agrees_ext Kt s hBσ hb₀ hk₀ hf₀ nm₀ m nm' hnm
  have hw : itemsString ws (t₀.norm σ).1.contour = itemsString ws t₀.clearStubs.contour := by
    rw [← RTree.word_toCTree _ ws nm' _ hrwu, hag.2.1,
      RTree.word_toCTree _ ws nm' _ (RTree.readoutWords_clearStubs t₀ hrw₀)]
  have hP := RTree.peel ws nm' t₀ [] []
  simp only [List.nil_append, List.append_nil] at hP
  obtain ⟨hok, -⟩ := RTree.norm_spec Kt s t₀ σ hBσ hb₀ hk₀ hf₀
  obtain ⟨m₀, hm₀⟩ := hok.grow
  have hnodes : ∀ y ∈ t₀.deadPeel ws nm' [], y.1.2.1 < ws.length := by
    intro y hy
    have hx : y.1 ∈ t₀.deadCross := by
      rw [← RTree.deadPeel_fst ws nm' t₀ []]; exact List.mem_map_of_mem hy
    have := RTree.deadCross_node t₀ hb₀ y.1 hx
    simp only [ws, hm₀, List.length_append]; omega
  obtain ⟨hfit, htgt⟩ := peel_tgt ws nm' hP (RTree.zitems_aligned t₀) hnodes
  have hsnd := slStubCups_snd ws nm' t₀ stubs hkn hst
  rw [RTree.zitems_snd] at hfit htgt
  rw [hw]
  refine ⟨slCupsFit_snd ws _ _ hsnd.symm _ hfit, ?_, ?_⟩
  · rw [slCupTgt_snd ws _ _ hsnd, htgt, RTree.zitems_snd, hVC]
    simp [itemsString, dualWord_append_sl]
  · simp [slLetters, hVC, itemsString, WordNode.dualWord]

/-! ## The value of the box with its cups -/

theorem slBoxVal_f {Gen : NVal → Prop} (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) Gen)
    (scale : ℕ → ℕ) (s : Bool) (t : RTree) (ws : WordProgram) (N : ℕ) (hbank : K.bank s (K.wire N))
    (hsrc : (K.detached t ws N).src = [K.wire N]) (o : List ℕ) :
    (slBoxVal K ops scale t ws N).f o [] = K.const (scale N) * (NVal.comp K.A.dim (K.base N) (K.detached t ws N)).f o [] := by
  have hbt := ops.base_tgt s N hbank
  simp only [slBoxVal, NVal.comp, NVal.smul, RecordKit.fixedVal, hsrc, hbt, if_true]
  rw [← sumOver_mul_left]
  refine sumOver_congr K.A.dim _ fun m hm => ?_
  have hf := ops.base_fixed s N hbank m [] hm List.Forall₂.nil
  simp only [RecordKit.fixedVal] at hf
  rw [hf]
  ring

theorem valid_dual_reverse {dim : ℕ → ℕ} {W : Word} {l : List ℕ} (h : Valid dim (WordNode.dualWord W) l) :
    Valid dim W l.reverse := by
  rw [dualWord_eq_map_flip] at h
  have := List.forall₂_reverse_iff.mpr h
  simpa [Valid, flipLetter] using this

theorem onWord_crossWord {letters : List ℕ} {ws : WordProgram} {p : ℕ} (h : MagicBlocks.OnWord letters (ws.word p))
    (inv : Bool) : MagicBlocks.OnWord letters (crossWord ws p inv) := by
  unfold crossWord
  split
  · intro a ha
    rw [dualWord_eq_map_flip] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    exact h b hb
  · exact h

theorem crossWord_not_dual (ws : WordProgram) (p : ℕ) (inv : Bool) :
    crossWord ws p (!inv) = WordNode.dualWord (crossWord ws p inv) := by
  rw [← dualWord_crossWord_not ws p inv, SymPlGH.Record.Direct.dualWord_dualWord]

/-- **The box of the normal form of a closed tree with the cups of its removed crossings has the value of the closed
tree** (Lemma 14.22 on records, with the cups): at the legs of the contour of `t₀` labelled by `ℓ`, read in the
opposite order, when these read the string of the contour. -/
theorem closed_box_cups (laws : KitLaws Kt letters decs) {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) Gen)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (g : DartCode) (s : Bool) {t₀ : RTree} {σ : WordProgram × ℕ} (hBσ : Backward σ.1)
    (hb₀ : t₀.NodesBelow σ.1.length) (hk₀ : ∀ κ ∈ t₀.keys, κ < σ.2) (hf₀ : t₀.ReadoutsFit σ.1)
    (hkn : t₀.keys.Nodup) (nm₀ : Naming) (m : WordProgram) (nm' : Naming)
    (hnm : ∀ κ < (t₀.norm σ).2.1.2, nm' κ = normNaming (t₀.norm σ).2.2 nm₀ κ)
    (hB : Backward ((t₀.norm σ).2.1.1 ++ m))
    (hw : ∀ p < ((t₀.norm σ).2.1.1 ++ m).length, ((t₀.norm σ).2.1.1 ++ m).word p ≠ [])
    (hon : ∀ p < ((t₀.norm σ).2.1.1 ++ m).length, MagicBlocks.OnWord letters (((t₀.norm σ).2.1.1 ++ m).word p))
    (hrw₀ : t₀.ReadoutWords (Kt.strand s) ((t₀.norm σ).2.1.1 ++ m) nm')
    (hl : ((t₀.norm σ).1.toCTree ((t₀.norm σ).2.1.1 ++ m) nm').leaves = [])
    (hwf : ((t₀.norm σ).1.toCTree ((t₀.norm σ).2.1.1 ++ m) nm').WF (Kt.strand s) letters)
    (hd : ((t₀.norm σ).1.toCTree ((t₀.norm σ).2.1.1 ++ m) nm').DecsIn (decs s))
    (hnd : ((t₀.norm σ).1.toCTree ((t₀.norm σ).2.1.1 ++ m) nm').legs.Nodup)
    {N : ℕ} (hN : test (s, (t₀.norm σ).1, (t₀.norm σ).2.1.1 ++ m) = some N)
    (stubs : List (ℕ × ℕ × Bool)) (hst : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString ((t₀.norm σ).2.1.1 ++ m) t₀.contour)
      ((readingLegs ((t₀.norm σ).2.1.1 ++ m) nm' t₀.ritems).map ℓ)) :
    let ws := (t₀.norm σ).2.1.1 ++ m
    (slCupVal K.A.dim ws (slStubCups ws t₀ stubs) (slBoxVal K ops scale (t₀.norm σ).1 ws N)).f
        ((readingLegs ws nm' t₀.ritems).map ℓ).reverse [] = closedTreeValue Kt s ws nm' t₀ ℓ := by
  intro ws
  set tu := (t₀.norm σ).1 with htu
  obtain ⟨hag, -, -, -⟩ := norm_agrees_ext Kt s hBσ hb₀ hk₀ hf₀ nm₀ m nm' hnm
  obtain ⟨hok, hb', -, hf', -⟩ := RTree.norm_spec Kt s t₀ σ hBσ hb₀ hk₀ hf₀
  obtain ⟨m₀, hm₀⟩ := hok.grow
  have hws : ws = σ.1 ++ (m₀ ++ m) := by simp only [ws, hm₀, List.append_assoc]
  have hbw : t₀.NodesBelow ws.length := RTree.nodesBelow_le (by simp [hws]) t₀ hb₀
  have hfw : t₀.ReadoutsFit ws := by rw [hws]; exact RTree.readoutsFit_of_append _ _ hBσ t₀ hb₀ hf₀
  have hbu : tu.NodesBelow ws.length := RTree.nodesBelow_le (by simp [ws]) tu hb'
  have hfu : tu.ReadoutsFit ws := RTree.readoutsFit_of_append _ _ hok.backward tu hb' hf'
  have hku : tu.keys.Nodup := (RTree.norm_keys t₀ σ hkn hk₀).1
  have hnu : tu.VertexNormal := by
    rcases RTree.norm_normal' t₀ σ with h | h
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨hbank, hsrc, -, -, -⟩ := sl_box_form hBF g s tu nm' hB hw hnu hbu hfu hku hl hwf hd hN
  -- peeling
  have hP := RTree.peel ws nm' t₀ [] []
  simp only [List.nil_append, List.append_nil] at hP
  set T := t₀.deadPeel ws nm' [] with hT'
  have hsnd := slStubCups_snd ws nm' t₀ stubs hkn hst
  rw [slCupVal_snd _ _ _ _ hsnd, ← RTree.zitems_fst, peel_value _ ws nm' hP]
  -- validity item by item
  have hzI : ZValid Kt.dim ws nm' ℓ t₀.zitems := by
    have := (valid_iff_zvalid Kt.dim ws nm' ℓ t₀.zitems (RTree.zitems_aligned t₀)).mp
    rw [RTree.zitems_snd, RTree.zitems_fst] at this
    exact this hv
  obtain ⟨hsubJ, hsubT⟩ := hP.sub
  have hzJ : ZValid Kt.dim ws nm' ℓ t₀.clearStubs.zitems := fun z hz => hzI z (hsubJ z hz)
  have hfc : t₀.clearStubs.ReadoutsFit ws := RTree.readoutsFit_clearStubs t₀ hfw
  have hlegs : readingLegs ws nm' (t₀.clearStubs.zitems.map Prod.fst) = (tu.toCTree ws nm').legs := by
    rw [RTree.zitems_fst, RTree.readingLegs_ritems ws nm' _ hfc, CTree.legs_eq_items, CTree.legs_eq_items, hag.1]
  have hword : (tu.toCTree ws nm').word (Kt.strand s) = itemsString ws (t₀.clearStubs.zitems.map Prod.snd) := by
    rw [hag.2.1, RTree.word_toCTree _ ws nm' _ (RTree.readoutWords_clearStubs t₀ hrw₀), RTree.zitems_snd]
  have hvu : Valid Kt.dim ((tu.toCTree ws nm').word (Kt.strand s)) ((tu.toCTree ws nm').legs.map ℓ) := by
    rw [hword, ← hlegs]
    exact (valid_iff_zvalid Kt.dim ws nm' ℓ _ (RTree.zitems_aligned _)).mpr hzJ
  rw [hlegs, slBoxVal_f ops scale s tu ws N hbank hsrc]
  have hbox := (hT s tu (oneBoxRecord g ws tu) nm' (runInv_oneBox K g hB hw hnu hbu hfu hku)
    (oneBox_mem_trees g ws tu) hl hwf hd hnd).2 N hN ℓ hvu
  simp only [oneBoxRecord] at hbox
  rw [hbox]
  -- the removed crossings
  have hdead : ∀ x ∈ t₀.deadCross, DeadOK (Kt.strand s) letters ws nm' ℓ x := by
    intro x hx
    rw [← RTree.deadPeel_fst ws nm' t₀ []] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hn, hf⟩ := hsubT y hy
    have vn := hzI _ hn
    have vf := hzI _ hf
    simp only [legs_nearItem, legs_farItem] at vn vf
    have hp : y.1.2.1 < ws.length := RTree.deadCross_node t₀ hbw y.1 (by
      rw [← RTree.deadPeel_fst ws nm' t₀ []]; exact List.mem_map_of_mem hy)
    refine ⟨onWord_crossWord (hon _ hp) _, ?_, vf⟩
    rw [crossWord_not_dual] at vn
    exact valid_dual_reverse vn
  unfold closedTreeValue
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [RTree.val_clearStubs (laws.magic s) (fun _ => 0) ℓ t₀ hdead p.val p.isLt, hag.2.2 p.val p.isLt,
    RTree.deadPeel_fst]

end SymPlGH.Paper.Section14Record
