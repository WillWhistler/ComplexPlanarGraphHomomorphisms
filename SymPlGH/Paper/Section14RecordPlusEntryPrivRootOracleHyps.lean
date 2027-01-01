module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivLeafNodesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootPortsC
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurns
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootTurnValues
public import SymPlGH.Paper.Section14RecordPlusRotLettersKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLKitTree

/-!
# The readers and the turn slots of the private expression at the kit (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

* The readers and the selections of the private expression of a covered record at the kit of the route read no
  colour (`kit_readsUnsummed`, `kit_selectsUnsummed`): outside the island cores they read the letters of the wires,
  which are old, and the transported bank currents; inside the island cores the decoders read the empty word and
  select the string of their readout wire.
* The oracle table of the private expression has no explicit letters, so its turn slots have no explicit slot
  (`turnLit_privTurns`); its turn slots are accepted by the reference test that accepts everything
  (`turnRefOK_true`); the turn coordinates of an expression are `nTurns` many (`length_wordCoords_turnCoords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The selections of an island core -/

section Island

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S)

/-- **A selection of a decoder of a tree**: the selection of the inputs or of all outputs but the last of the decoder
of a listed readout of the tree, at the index `k` of its written words. -/
def IslSelect (g : GTree) (k : ℕ) (ls : List (Fin n)) : Prop :=
  ∃ (k' l : ℕ) (Z : Word) (kd : Fin S.coupons), DecIn g k k' l Z ∧ I.dec l = some kd ∧
    (ls = S.input kd ∨ ls = (S.output kd).dropLast)

/-- **The leaves of an enlarged recursion read no reader, and its selections are those of its decoders.** -/
theorem islandBody_readSel :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → ∀ (o₁ : ℕ) (x : ℕ × CExpr S),
      x ∈ leavesFrom e o₁ → (∀ a, x.2 ≠ .read a) ∧ ∀ ls, x.2 = .select ls → IslSelect I g k ls
  | .unit, _, _, h, _, _, _ => by simp [islandBody] at h
  | .prod a b, k, e, h, o₁, x, hx => by
      have hA : ∀ ea, islandBody I a k = some ea → ∀ o x, x ∈ leavesFrom ea o →
          (∀ a', x.2 ≠ .read a') ∧ ∀ ls, x.2 = .select ls → IslSelect I (.prod a b) k ls := by
        intro ea ha o x hx
        obtain ⟨h1, h2⟩ := islandBody_readSel a k ea ha o x hx
        refine ⟨h1, fun ls hls => ?_⟩
        obtain ⟨k', l, Z, kd, hd, h3, h4⟩ := h2 ls hls
        exact ⟨k', l, Z, kd, .prodL hd, h3, h4⟩
      have hB : ∀ eb, islandBody I b (k + a.islandWords) = some eb → ∀ o x, x ∈ leavesFrom eb o →
          (∀ a', x.2 ≠ .read a') ∧ ∀ ls, x.2 = .select ls → IslSelect I (.prod a b) k ls := by
        intro eb hb o x hx
        obtain ⟨h1, h2⟩ := islandBody_readSel b _ eb hb o x hx
        refine ⟨h1, fun ls hls => ?_⟩
        obtain ⟨k', l, Z, kd, hd, h3, h4⟩ := h2 ls hls
        exact ⟨k', l, Z, kd, .prodR hd, h3, h4⟩
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; cases h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact hB _ hb o₁ x hx
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact hA _ ha o₁ x hx
          | some eb =>
              rw [ha, hb] at h
              cases h
              simp only [leavesFrom, List.mem_append, List.mem_singleton] at hx
              rcases hx with rfl | hx | hx
              · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
              · exact hA ea ha _ x hx
              · exact hB eb hb _ x hx
  | .strip Y c, k, e, h, o₁, x, hx => by
      unfold islandBody at h
      cases hc : islandBody I c (k + 3) with
      | none => rw [hc] at h; cases h
      | some ec =>
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [leavesFrom, List.mem_append, List.mem_singleton] at hx
          rcases hx with rfl | rfl | hx | rfl
          · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
          · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
          · obtain ⟨h1, h2⟩ := islandBody_readSel c _ ec hc _ x hx
            refine ⟨h1, fun ls hls => ?_⟩
            obtain ⟨k', l, Z, kd, hd, h3, h4⟩ := h2 ls hls
            exact ⟨k', l, Z, kd, .strip hd, h3, h4⟩
          · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | .dec l Z, k, e, h, o₁, x, hx => by
      unfold islandBody at h
      cases hd : I.dec l with
      | none => rw [hd] at h; cases h
      | some kd =>
          rw [hd] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [decoderExpr, leavesFrom, List.mem_append, List.mem_singleton, or_assoc] at hx
          have hsel : ∀ ls, (ls = S.input kd ∨ ls = (S.output kd).dropLast) → IslSelect I (.dec l Z) k ls :=
            fun ls hls => ⟨k, l, Z, kd, .dec l Z k, hd, hls⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            refine ⟨fun _ h => (by cases h), fun ls h => ?_⟩ <;> cases h
          · exact hsel _ (Or.inl rfl)
          · exact hsel _ (Or.inr rfl)

/-- **The leaves of an island core read no reader, and its selections are those of its decoders.** -/
theorem islandCore_readSel {pN : ℕ × Bool} {g : GTree} {J : CExpr S} (h : islandCore I pN g = some J) (o₁ : ℕ)
    (x : ℕ × CExpr S) (hx : x ∈ leavesFrom J o₁) :
    (∀ a, x.2 ≠ .read a) ∧ ∀ ls, x.2 = .select ls → IslSelect I g 0 ls := by
  obtain ⟨e, he, rfl⟩ := islandCore_eq I h
  simp only [leavesFrom, List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | rfl | hx
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · exact islandBody_readSel I g 0 e he _ x hx

end Island

/-! ## The turn slots of an oracle table without explicit letters -/

section Turns

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] {G : Type}

/-- **A selection without explicit letters**: its explicit parts are empty. -/
def DecoSel.LitFree : DecoSel R₀ G → Prop
  | .lit s => s = []
  | .ref _ _ _ => True
  | .cat x y => DecoSel.LitFree x ∧ DecoSel.LitFree y
  | .dupRef _ _ _ _ => True

theorem litFree_map {G' : Type} (f : G → G') : ∀ x : DecoSel R₀ G, DecoSel.LitFree x → DecoSel.LitFree (x.map f)
  | .lit _, h => h
  | .ref _ _ _, _ => trivial
  | .cat x y, h => ⟨litFree_map f x h.1, litFree_map f y h.2⟩
  | .dupRef _ _ _ _, _ => trivial

theorem litFree_catAll : ∀ xs : List (DecoSel R₀ G), (∀ x ∈ xs, DecoSel.LitFree x) →
    DecoSel.LitFree (DecoSel.catAll xs)
  | [], _ => (rfl : ([] : SelWord R₀) = [])
  | x :: xs, h => ⟨h x List.mem_cons_self, litFree_catAll xs fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem litFree_cupSegs (ks : List (ℕ × Bool × G)) : DecoSel.LitFree (cupSegs (R := R₀) ks) := by
  unfold cupSegs
  refine litFree_catAll _ fun x hx => ?_
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> trivial

variable (ws : WordProgram) (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)

/-- **The oracle table of the evaluation expression has no explicit letters.** -/
theorem litFree_privTurnAt (base off : ℕ) (J : CExpr R₀.signature) :
    DecoSel.LitFree (privTurnAt ws rail trL slL dlL cb base off J) := by
  cases J with
  | cup q => exact litFree_cupSegs _
  | cap q =>
      simp only [privTurnAt, wordTurnAt]
      split_ifs
      · exact (rfl : ([] : SelWord R₀) = [])
      · exact litFree_cupSegs _
  | table l s t =>
      simp only [privTurnAt, stripSelN, leafSelC]
      split_ifs
      · trivial
      · exact ⟨(rfl : ([] : SelWord R₀) = []), trivial, trivial, (rfl : ([] : SelWord R₀) = [])⟩
      · exact ⟨⟨trivial, (rfl : ([] : SelWord R₀) = [])⟩, trivial, (rfl : ([] : SelWord R₀) = [])⟩
      · refine litFree_catAll _ fun x hx => ?_
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
        obtain ⟨k, -, hx⟩ := hx
        rcases hx with rfl | rfl | rfl | rfl <;> trivial
      · exact (rfl : ([] : SelWord R₀) = [])
  | occ _ => exact (rfl : ([] : SelWord R₀) = [])
  | read _ => exact (rfl : ([] : SelWord R₀) = [])
  | select _ => exact (rfl : ([] : SelWord R₀) = [])
  | identity _ => exact (rfl : ([] : SelWord R₀) = [])
  | comp _ _ => exact (rfl : ([] : SelWord R₀) = [])
  | tensor _ _ => exact (rfl : ([] : SelWord R₀) = [])

theorem litFree_privTurns (base : ℕ) (c : CExpr R₀.signature) :
    ∀ p ∈ privTurns ws rail trL slL dlL cb base c, DecoSel.LitFree p.2 := by
  intro p hp
  unfold privTurns at hp
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
  exact litFree_privTurnAt ws rail trL slL dlL cb base e.1 e.2.2

variable {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- The data of a selection without explicit letters are references. -/
theorem litFree_selDataL_inl : ∀ (x : DecoSel R₀ ℕ), DecoSel.LitFree x → ∀ (ls : List H),
    ∀ dd ∈ selDataL T lo tl hreaders₀ P x ls, ∃ dl, dd = .inl dl
  | .lit s, h, ls, dd, hd => by
      have hs : s = [] := h
      subst hs
      simp [selDataL, LiftedLetters.selWordL] at hd
  | .ref j m b, _, ls, dd, hd => by
      simp only [selDataL, List.mem_map] at hd
      obtain ⟨t, -, rfl⟩ := hd
      exact ⟨_, rfl⟩
  | .cat x y, h, ls, dd, hd => by
      simp only [selDataL, List.mem_append] at hd
      rcases hd with hd | hd
      · exact litFree_selDataL_inl x h.1 _ dd hd
      · exact litFree_selDataL_inl y h.2 _ dd hd
  | .dupRef _ _ _ _, _, _, dd, hd => by simp [selDataL] at hd

/-- The data of the turn slots of an oracle table without explicit letters are references. -/
theorem litFree_turnDataL_inl (turns : List (ℕ × DecoSel R₀ ℕ)) (hturns : ∀ p ∈ turns, DecoSel.LitFree p.2)
    (lifts : List (List H)) : ∀ (c : CExpr R₀.signature) (off : ℕ),
      ∀ dd ∈ turnDataL T lo tl hreaders₀ turns lifts P c off, ∃ dl, dd = .inl dl := by
  have hword : ∀ off, DecoSel.LitFree ((turns.lookup off).getD (.lit [])) := by
    intro off
    cases h : turns.lookup off with
    | none => exact (rfl : ([] : SelWord R₀) = [])
    | some x =>
        have hm : ∀ (L : List (ℕ × DecoSel R₀ ℕ)), L.lookup off = some x → (off, x) ∈ L := by
          intro L
          induction L with
          | nil => intro h; cases h
          | cons p L ih =>
              intro h
              obtain ⟨p1, p2⟩ := p
              by_cases hp : off = p1
              · subst hp
                simp only [List.lookup_cons, BEq.rfl, Option.some.injEq] at h
                subst h
                exact List.mem_cons_self
              · rw [List.lookup_cons, show (off == p1) = false from beq_false_of_ne hp] at h
                exact List.mem_cons_of_mem _ (ih h)
        exact hturns _ (hm turns h)
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro off dd hd
      simp only [turnDataL, List.mem_append] at hd
      rcases hd with hd | hd
      · exact ihf _ dd hd
      · exact ihg _ dd hd
  | tensor f g ihf ihg =>
      intro off dd hd
      simp only [turnDataL, List.mem_append] at hd
      rcases hd with hd | hd
      · exact ihf _ dd hd
      · exact ihg _ dd hd
  | table _ _ _ => intro off dd hd; exact litFree_selDataL_inl hreaders₀ P _ (hword off) _ dd hd
  | identity _ => intro off dd hd; exact litFree_selDataL_inl hreaders₀ P _ (hword off) _ dd hd
  | cup _ => intro off dd hd; exact litFree_selDataL_inl hreaders₀ P _ (hword off) _ dd hd
  | cap _ => intro off dd hd; exact litFree_selDataL_inl hreaders₀ P _ (hword off) _ dd hd
  | occ _ => intro off dd hd; simp [turnDataL] at hd
  | read _ => intro off dd hd; simp [turnDataL] at hd
  | select _ => intro off dd hd; simp [turnDataL] at hd

/-- **The turn slots of the oracle table of the evaluation expression have no explicit slot** (the hypothesis `hlit`
of `privRoot_hO` at the turn tuple of the oracle of the base of the route), with its members renamed. -/
theorem turnLit_privTurns (M base : ℕ) (c c' : CExpr R₀.signature) (lifts : List (List H)) (m : ℕ) :
    turnLit (turnDataL T lo tl hreaders₀ (renameMembers (· + M) (privTurns ws rail trL slL dlL cb base c)) lifts P
      c' 0) m = none := by
  have hlf : ∀ p ∈ renameMembers (· + M) (privTurns ws rail trL slL dlL cb base c), DecoSel.LitFree p.2 := by
    intro p hp
    unfold renameMembers at hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact litFree_map _ _ (litFree_privTurns ws rail trL slL dlL cb base c p' hp')
  unfold turnLit
  cases h : (turnDataL T lo tl hreaders₀ (renameMembers (· + M) (privTurns ws rail trL slL dlL cb base c)) lifts P
      c' 0)[m]? with
  | none => rfl
  | some dd =>
      obtain ⟨dl, rfl⟩ := litFree_turnDataL_inl hreaders₀ P _ hlf lifts c' 0 dd (List.mem_of_getElem? h)
      rfl

/-- **Every turn slot passes the reference test that accepts every datum** (the hypothesis `href` of `privRoot_hO`). -/
theorem turnRefOK_true (data : List (SlotDatum RT)) (m : ℕ) : TurnRefOK (fun _ => true) data m :=
  fun _ _ => rfl

/-- **The turn coordinates of an expression are `nTurns` many** (the hypothesis `hwc` of `privRoot_hO` at the turn
coordinates). -/
theorem length_wordCoords_turnCoords (X : CompressedExpansion R₀.signature)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (c : CExpr R₀.signature) :
    (wordCoords ws X (turnCoords X letterCup ws) c).length = nTurns X ws letterCup c := rfl

end Turns

/-! ## The readers and the selections at the kit -/

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (K : RecordKit)

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2

/-- **A leaf reading no colour**: a reader of an unsummed letter, or a selection of unsummed letters. -/
def KitReadsOK (g : CExpr (plusRD X 𝐑 𝐱).signature) : Prop :=
  (∀ a, g = .read a → plusSm X 𝐑 𝐱 a = false) ∧ (∀ ls, g = .select ls → ∀ a ∈ ls, plusSm X 𝐑 𝐱 a = false)

/-- The letters of the wires are not colours. -/
theorem plusSm_wl_route {a x : Letter} (hx : x ∈ (𝐂𝐚𝐭).wl a) : plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 x) = false :=
  plusSm_old X 𝐑 𝐱 (plusCatalogue_wiresOld X 𝐁 𝐕 a x hx)

/-- **The leaves of the evaluation expression of a covered record at the kit of the route read no colour**:
outside the island cores the readers and selections of the legs on the letters of the wires, the selections of the
targets of the fixed tensors and the readers of the transported bank currents; inside the island cores the
selections of the decoders, of the empty word and of the string of the readout wire. -/
theorem kit_leavesReadsOK (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (sel starts : ℕ → ℕ → ℕ → Bool) :
    ∀ e ∈ leavesFrom 𝐜𝐄 0, KitReadsOK X e.2 := by
  have hleafRS : ∀ g : CExpr (plusRD X 𝐑 𝐱).signature, (∀ a, g ≠ .read a) → (∀ ls, g ≠ .select ls) →
      KitReadsOK X g := fun g h1 h2 => ⟨fun a h => absurd h (h1 a), fun ls h => absurd h (h2 ls)⟩
  have hLO := leavesOut_evalWithGAtP 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r hcov (fun _ => True)
    (fun _ => True) (fun a => plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 a) = false) (island := fun _ => true)
    (Lf := KitReadsOK X)
    (Core := fun J => ∀ (o₁ : ℕ) (x : ℕ × CExpr (plusRD X 𝐑 𝐱).signature), x ∈ leavesFrom J o₁ → KitReadsOK X x.2)
    (fun p _ => hleafRS _ (fun _ h => by cases h) (fun _ h => by cases h))
    (fun p _ => hleafRS _ (fun _ h => by cases h) (fun _ h => by cases h))
    (fun Y M hM => ⟨fun a h => by
      cases h
      exact plusSm_bank X 𝐑 𝐱 (trW_bank X Y hM), fun _ h => by cases h⟩)
    (fun q _ => hleafRS _ (fun _ h => by cases h) (fun _ h => by cases h)) (fun _ _ => trivial) (fun _ _ => trivial)
    trivial
    (fun _ _ _ _ _ => hleafRS _ (fun _ h => by cases h) (fun _ h => by cases h))
    (fun _ _ _ => trivial)
    (fun _ _ _ => hleafRS _ (fun _ h => by cases h) (fun _ h => by cases h))
    (fun _ _ _ => trivial)
    (fun i j o a ha => by
      unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
      split_ifs
      · show KitReadsOK X _
        refine ⟨fun b h => ?_, fun ls h b hb => ?_⟩
        · cases h
        · cases h
          rw [List.mem_singleton.mp hb]
          exact ha
      · show KitReadsOK X _
        refine ⟨fun b h => ?_, fun ls h => ?_⟩
        · cases h
          exact ha
        · cases h
      · exact hleafRS _ (fun _ h => by cases h) (fun _ h => by cases h))
    (fun t w a ha => by
      unfold evalBankWord at ha
      split at ha
      · exact plusSm_wl_route X ha
      · cases ha)
    (fun t s g k _ a ha => by
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp ha
      exact plusSm_wl_route X hb)
    (fun _ _ _ _ _ => hleafRS _ (fun _ h => by cases h) (fun _ h => by cases h))
    (fun t s g k _ => ⟨fun _ h => (by cases h), fun ls h a ha => by
      cases h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b', -, hb'⟩ := List.mem_flatMap.mp hb
      exact plusSm_wl_route X hb'⟩)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun i t w sg core hi hsg hc => ⟨rfl, fun o₁ x hx => ?_⟩)
  · intro e he
    by_cases hL : KitReadsOK X e.2
    · exact hL
    · obtain ⟨J, o', i', vb', -, -, hJ, hJe⟩ := leaf_in_core _ hLO 0 he hL
      exact hJ _ e hJe
  · obtain ⟨hnr, hns⟩ := islandCore_readSel _ hc o₁ x hx
    refine ⟨fun a h => absurd h (hnr a), fun ls hls a ha => ?_⟩
    obtain ⟨k', l, Z, kd, hdi, hkd, hls'⟩ := hns ls hls
    obtain ⟨d, hd, hl, -, -⟩ := decIn_toG ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false)
      ((𝐄𝐯).decZ sg.1) (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) sg.2.2 ((𝐂𝐚𝐭).emptyAddr r.program, false) ((𝐄𝐯).labCl sg.1 sg.2.1)
      ((𝐄𝐯).labCu sg.1) ((𝐄𝐯).labDp sg.1) ((𝐄𝐯).labSl sg.1) ((𝐄𝐯).labDl sg.1) ((𝐄𝐯).decs sg.1)
      (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r)
      ((𝐂𝐚𝐭).plusProgram r.program).word ((𝐄𝐯).decL sg.1)
      (kit_word_islandAddr X 𝐁 𝐕 K r _ ⟨[], (List.append_nil _).symm⟩ i t w sg hi hsg)
      sg.2.2 0 (fun j ξ h => by simpa using h)
      (fun d _ a ha => portWord_leafAddr X 𝐁 𝐕 r.program (plusOld_letters X 𝐁 𝐕 (𝐁.old _ a ha))) hdi
    have hkd₀ : (𝐄𝐯).decs sg.1 l = some kd := hkd
    have hkd' : kitDec X 𝐁 𝐕 (𝐁.label sg.1 d) = some kd := by
      rw [hl] at hkd₀
      exact hkd₀
    rcases hls' with hls' | hls'
    · rw [hls'] at ha
      rw [kitDec_input_nil X hkd'] at ha
      cases ha
    · rw [hls'] at ha
      change a ∈ ((plusRD X 𝐑 𝐱).signature.output kd).dropLast at ha
      have hcv : (𝐂𝐚𝐭).NodeCovered r.program K (.detached t w) := hcov _ (List.mem_of_getElem? hi)
      simp only [PlusCatalogue.NodeCovered] at hcv
      obtain ⟨m, hsrc, -, -, -, htc⟩ := hcv
      have hsg' := hsg
      unfold evalDetached at hsg'
      rw [hsrc] at hsg'
      cases hsg'
      obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp (detachedP_decs_readout 𝐂𝐚𝐭 r.program _ t htc d hd)
      rw [kitDec_output_of_readout X _ hkk hkd', List.map_append, List.map_cons, List.map_nil,
        List.dropLast_concat] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact plusSm_old X 𝐑 𝐱 (𝐁.old _ b hb)

/-- **The readers of the private expression at the kit of the route read no colour** (the hypothesis `hread` of
`privRoot_hO`). -/
theorem kit_readsUnsummed (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (sel starts : ℕ → ℕ → ℕ → Bool) :
    ∀ o a, (o, CExpr.read a) ∈ leavesFrom 𝐜𝐄 0 → plusSm X 𝐑 𝐱 a = false :=
  fun _ a h => (kit_leavesReadsOK X K r hcov sel starts _ h).1 a rfl

/-- **The selections of the private expression at the kit of the route select no colour** (the hypothesis `hsel` of
`privRoot_hO`). -/
theorem kit_selectsUnsummed (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (sel starts : ℕ → ℕ → ℕ → Bool) :
    ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom 𝐜𝐄 0 → ∀ a ∈ ls, plusSm X 𝐑 𝐱 a = false :=
  fun _ ls h => (kit_leavesReadsOK X K r hcov sel starts _ h).2 ls rfl

end Kit

end SymPlGH.Paper.Section14Record
