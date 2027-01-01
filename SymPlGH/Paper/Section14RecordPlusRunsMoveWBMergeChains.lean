module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTransfer

/-!
# Two faces merged into one: the chains (Lemma 14.40, (R3); Theorem 14.10, `The diagram`)

For two faces merged into one (`Record.FaceMerge`), the occurrences of an old node move forward with the letters
(`Record.mergeFwdB`): an occurrence in one of the two merged contents to the occurrence `inh` of the merged content
that it becomes, an occurrence in another face to the same occurrence at its new face, an occurrence at a side of a
removed key to the occurrence `cap` at the bend that closes it, an occurrence at a kept side to itself.
`Record.FaceMergeBlocks` asks of the merged content that every step of a chain of the old diagram at the two merged
contents goes into a chain of the merged diagram (inside a content, to a kept side, to a removed side, between two
removed sides), that every occurrence of an old node in the merged content is chained to an old occurrence moved
forward, and that any two occurrences of a new node are chained. Then the chains of the old diagram give those of
the merged one (`Record.FaceMerge.chains`), and the merged record keeps the runs of the diagram
(`Record.FaceMerge.plusRunInvW_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## Occurrences and chains -/

theorem wOcc_of_wBlockAt {r : Record} {q p : ℕ} (hq : q < r.program.length) {B : WBlock}
    (hB : Record.WBlockAt Cat K r q B) (hp : p < Record.itemLen Cat r q) :
    Record.WOcc Cat K r q p (Record.wLetter Cat r q B p) := by
  cases B with
  | content f X =>
    refine ⟨hB.1, (occLetter_iff _ _ _ _ _).mpr ⟨?_, X, hB.2, rfl⟩⟩
    rw [Cat.word_flatAddr _ _ hq]; exact hp
  | side κ c off rev =>
    obtain ⟨hkc, p', hp', ho⟩ := hB
    exact ⟨hp, hkc, p', hp', (off, rev), ho, rfl⟩

/-- A chain inside the content of a face is a chain of the diagram. -/
theorem wChain_of_chainLinked {r : Record} {f q : ℕ} (hf : f < r.faces.length) {B B' : OccBlock}
    (h : ChainLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f))
      (Cat.flatAddr r.program q) B B') :
    Record.WChainLinked Cat K r q (.content f B) (.content f B') := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨⟨hf, hab.1⟩, ⟨hf, hab.2.1⟩, rfl, hab.2.2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

open Classical in
/-- **The old occurrences, forward** (see the head of the file). -/
def Record.mergeFwdB (R : Record) (fB fD mF : ℕ) (φ : ℕ → ℕ) (Gn : ℕ → Prop) (inh : ℕ → OccBlock → OccBlock)
    (cap : ℕ → ℕ → ℕ → ℕ → Bool → OccBlock) (q : ℕ) : WBlock → WBlock
  | .content f B => if f = fB ∨ f = fD then .content mF (inh f B) else .content (mergeFaceInv R φ f) B
  | .side κ c off rev => if Gn κ then .content mF (cap q κ c off rev) else .side κ c off rev

/-- **The occurrences of the merged content** (see the head of the file): `n₀` is the number of the old nodes. -/
structure Record.FaceMergeBlocks (r R : Record) (fB fD mF : ℕ) (φ : ℕ → ℕ) (Gn : ℕ → Prop) (n₀ : ℕ)
    (inh : ℕ → OccBlock → OccBlock) (cap : ℕ → ℕ → ℕ → ℕ → Bool → OccBlock) : Prop where
  inhStep : ∀ q < n₀, 0 < Record.itemLen Cat r q → ∀ fx, (fx = fB ∨ fx = fD) → ∀ B B',
    Record.WBlockAt Cat K r q (.content fx B) → Record.WBlockAt Cat K r q (.content fx B') →
    Record.WStep Cat K r q (.content fx B) (.content fx B') →
    Record.WChainLinked Cat K R q (.content mF (inh fx B)) (.content mF (inh fx B'))
  tgtStep : ∀ q < n₀, 0 < Record.itemLen Cat r q → ∀ fx, (fx = fB ∨ fx = fD) → ∀ B κ c off rev, ¬ Gn κ →
    Record.WBlockAt Cat K r q (.content fx B) → Record.WBlockAt Cat K r q (.side κ c off rev) →
    Record.WStep Cat K r q (.content fx B) (.side κ c off rev) →
    Record.WChainLinked Cat K R q (.content mF (inh fx B)) (.side κ c off rev)
  capStep : ∀ q < n₀, 0 < Record.itemLen Cat r q → ∀ fx, (fx = fB ∨ fx = fD) → ∀ B κ c off rev, Gn κ →
    Record.WBlockAt Cat K r q (.content fx B) → Record.WBlockAt Cat K r q (.side κ c off rev) →
    Record.WStep Cat K r q (.content fx B) (.side κ c off rev) →
    Record.WChainLinked Cat K R q (.content mF (inh fx B)) (.content mF (cap q κ c off rev))
  capSide : ∀ q < n₀, 0 < Record.itemLen Cat r q → ∀ κ c off rev c' off' rev', Gn κ →
    Record.WBlockAt Cat K r q (.side κ c off rev) → Record.WBlockAt Cat K r q (.side κ c' off' rev') →
    Record.WStep Cat K r q (.side κ c off rev) (.side κ c' off' rev') →
    Record.WChainLinked Cat K R q (.content mF (cap q κ c off rev)) (.content mF (cap q κ c' off' rev'))
  mergedBack : ∀ q < n₀, 0 < Record.itemLen Cat r q → ∀ B,
    OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) (Cat.flatAddr r.program q) B →
    ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧
      Record.WChainLinked Cat K R q (.content mF B) (Record.mergeFwdB R fB fD mF φ Gn inh cap q B₀)
  newChains : ∀ q, n₀ ≤ q → q < R.program.length → ¬ Record.SharedLeaf K R q → (∃ p x, Record.WOcc Cat K R q p x) →
    ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B'

section Chains

variable {Cat K} {r R : Record} {fB fD mF : ℕ} {φ : ℕ → ℕ} {Gn : ℕ → Prop} {β : ℕ × ℕ → WPos}
  {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop} {G : ℕ → ℕ → ℕ → WPos} {n₀ : ℕ}
  {inh : ℕ → OccBlock → OccBlock} {cap : ℕ → ℕ → ℕ → ℕ → Bool → OccBlock}
  (h : Record.FaceMerge Cat K r R fB fD mF φ Gn β δ Rel G)
  (hb : Record.FaceMergeBlocks Cat K r R fB fD mF φ Gn n₀ inh cap)
include h

theorem Record.FaceMerge.fwdB_merged {f : ℕ} (hf : f = fB ∨ f = fD) (q : ℕ) (B : OccBlock) :
    Record.mergeFwdB R fB fD mF φ Gn inh cap q (.content f B) = .content mF (inh f B) := by
  simp [Record.mergeFwdB, hf]

theorem Record.FaceMerge.fwdB_other {f : ℕ} (hB : f ≠ fB) (hD : f ≠ fD) (q : ℕ) (B : OccBlock) :
    Record.mergeFwdB R fB fD mF φ Gn inh cap q (.content f B) = .content (mergeFaceInv R φ f) B := by
  simp [Record.mergeFwdB, hB, hD]

theorem Record.FaceMerge.fwdB_gone {κ : ℕ} (hg : Gn κ) (q c off : ℕ) (rev : Bool) :
    Record.mergeFwdB R fB fD mF φ Gn inh cap q (.side κ c off rev) = .content mF (cap q κ c off rev) := by
  simp [Record.mergeFwdB, hg]

theorem Record.FaceMerge.fwdB_kept {κ : ℕ} (hg : ¬ Gn κ) (q c off : ℕ) (rev : Bool) :
    Record.mergeFwdB R fB fD mF φ Gn inh cap q (.side κ c off rev) = .side κ c off rev := by
  simp [Record.mergeFwdB, hg]

theorem Record.FaceMerge.itemLen_eq : Record.itemLen Cat R = Record.itemLen Cat r := itemLen_of_program Cat h.prog

theorem Record.FaceMerge.wLetter_eq (q : ℕ) (B : WBlock) (p : ℕ) :
    Record.wLetter Cat R q B p = Record.wLetter Cat r q B p := by
  cases B <;> simp only [Record.wLetter, h.prog, h.itemLen_eq]

theorem Record.FaceMerge.side_block {q κ c off : ℕ} {rev : Bool} (hg : ¬ Gn κ) :
    Record.WBlockAt Cat K R q (.side κ c off rev) ↔ Record.WBlockAt Cat K r q (.side κ c off rev) := by
  rw [wBlockAt_side_iff, wBlockAt_side_iff]
  exact (h.kept κ hg).sideOcc q c (off, rev)

theorem Record.FaceMerge.side_block_kept {q κ c off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K R q (.side κ c off rev)) : ¬ Gn κ := by
  intro hg
  obtain ⟨h1, h2⟩ := h.goneNew κ hg
  rcases hB.1 with ⟨p', hp, -⟩ | ⟨p', d, hp, -⟩
  · exact h1 p' hp
  · exact h2 p' d hp

/-- An old occurrence in a face other than the two merged ones, at its new face. -/
theorem Record.FaceMerge.block_other {q g : ℕ} {B : OccBlock} (hB : Record.WBlockAt Cat K r q (.content g B))
    (hgB : g ≠ fB) (hgD : g ≠ fD) : Record.WBlockAt Cat K R q (.content (mergeFaceInv R φ g) B) := by
  obtain ⟨hlt, he⟩ := h.inv_spec hB.1 hgD
  refine ⟨hlt, ?_⟩
  rw [h.tag _ hlt (h.inv_ne hB.1 hgB hgD), he, h.prog]; exact hB.2

include hb

/-- **Every occurrence of an old node in the merged diagram is chained to an old occurrence moved forward.** -/
theorem Record.FaceMerge.block_back {q : ℕ} (hq : q < n₀) (hn : 0 < Record.itemLen Cat r q) {B : WBlock}
    (hB : Record.WBlockAt Cat K R q B) :
    ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧
      Record.WChainLinked Cat K R q B (Record.mergeFwdB R fB fD mF φ Gn inh cap q B₀) := by
  cases B with
  | side κ c off rev =>
    have hg := h.side_block_kept hB
    exact ⟨_, (h.side_block hg).mp hB, by rw [h.fwdB_kept hg]; exact Relation.EqvGen.refl _⟩
  | content f B =>
    by_cases hm : f = mF
    · subst hm
      refine hb.mergedBack q hq hn B ?_
      have := hB.2; rw [h.prog] at this; exact this
    · obtain ⟨hB', hD'⟩ := h.other_ne hB.1 hm
      refine ⟨.content (φ f) B, ⟨h.face_lt f hB.1, ?_⟩, ?_⟩
      · have := hB.2
        rw [h.tag f hB.1 hm, h.prog] at this; exact this
      · rw [h.fwdB_other hB' hD', h.inv_self hB.1]; exact Relation.EqvGen.refl _

/-- **A step of a chain of the old diagram goes into a chain of the merged one.** -/
theorem Record.FaceMerge.step_fwd {q : ℕ} (hq : q < n₀) (hn : 0 < Record.itemLen Cat r q) {B B' : WBlock}
    (hB : Record.WBlockAt Cat K r q B) (hB' : Record.WBlockAt Cat K r q B') (hs : Record.WStep Cat K r q B B') :
    Record.WChainLinked Cat K R q (Record.mergeFwdB R fB fD mF φ Gn inh cap q B)
      (Record.mergeFwdB R fB fD mF φ Gn inh cap q B') := by
  cases B with
  | content f X =>
    cases B' with
    | content f' X' =>
      obtain ⟨rfl, hst⟩ := hs
      by_cases hBD : f = fB ∨ f = fD
      · rw [h.fwdB_merged hBD, h.fwdB_merged hBD]
        exact hb.inhStep q hq hn f hBD X X' hB hB' ⟨rfl, hst⟩
      · rw [not_or] at hBD
        rw [h.fwdB_other hBD.1 hBD.2, h.fwdB_other hBD.1 hBD.2]
        obtain ⟨hlt, he⟩ := h.inv_spec hB.1 hBD.2
        have hne := h.inv_ne hB.1 hBD.1 hBD.2
        refine Relation.EqvGen.rel _ _ ⟨h.block_other hB hBD.1 hBD.2, h.block_other hB' hBD.1 hBD.2, rfl, ?_⟩
        rw [h.tag _ hlt hne, he, h.prog]; exact hst
    | side κ c off rev =>
      by_cases hg : Gn κ
      · have hBD : f = fB ∨ f = fD := by
          obtain ⟨hf, j, b, -, hsl⟩ := hs 0 hn
          exact h.goneFace f hf j κ c _ hg hsl
        rw [h.fwdB_merged hBD, h.fwdB_gone hg]
        exact hb.capStep q hq hn f hBD X κ c off rev hg hB hB' hs
      · rw [h.fwdB_kept hg]
        by_cases hBD : f = fB ∨ f = fD
        · rw [h.fwdB_merged hBD]
          exact hb.tgtStep q hq hn f hBD X κ c off rev hg hB hB' hs
        · rw [not_or] at hBD
          rw [h.fwdB_other hBD.1 hBD.2]
          obtain ⟨hlt, he⟩ := h.inv_spec hB.1 hBD.2
          have hne := h.inv_ne hB.1 hBD.1 hBD.2
          refine Relation.EqvGen.rel _ _ ⟨h.block_other hB hBD.1 hBD.2, (h.side_block hg).mpr hB', fun p hp => ?_⟩
          rw [h.itemLen_eq] at hp
          rw [h.wLetter_eq, h.wLetter_eq]
          obtain ⟨hf, j, b, hj, hsl⟩ := hs p hp
          refine ⟨hlt, j, b, ?_, ?_⟩
          · rw [h.tag _ hlt hne, he, h.prog]; exact hj
          · rw [h.slots _ hlt hne, he]; exact hsl
  | side κ c off rev =>
    cases B' with
    | content f X => exact hs.elim
    | side κ' c' off' rev' =>
      have hκ : κ = κ' := (hs 0 hn).1
      subst hκ
      by_cases hg : Gn κ
      · rw [h.fwdB_gone hg, h.fwdB_gone hg]
        exact hb.capSide q hq hn κ c off rev c' off' rev' hg hB hB' hs
      · rw [h.fwdB_kept hg, h.fwdB_kept hg]
        refine Relation.EqvGen.rel _ _ ⟨(h.side_block hg).mpr hB, (h.side_block hg).mpr hB', fun p hp => ?_⟩
        rw [h.itemLen_eq] at hp
        rw [h.wLetter_eq, h.wLetter_eq]
        simp only [Record.wLetter]
        have := hs p hp
        simp only [Record.wLetter] at this
        exact ((h.kept κ hg).join _ _ _ _ _).mpr this

/-- **The chains of the merged diagram.** -/
theorem Record.FaceMerge.chains (hr : PlusRunInvW Cat K r) : Record.WRibbonsChain Cat K R := by
  intro q hq hsh hex B₁ B₂ hB₁ hB₂
  by_cases hn₀ : n₀ ≤ q
  · exact hb.newChains q hn₀ hq hsh hex B₁ B₂ hB₁ hB₂
  have hq₀ : q < n₀ := by omega
  have hqr : q < r.program.length := by rw [← h.prog]; exact hq
  obtain ⟨p, x, hx⟩ := hex
  have hp : p < Record.itemLen Cat r q := by rw [← h.itemLen_eq]; exact (block_of_wOcc Cat K hq hx).1
  have hn : 0 < Record.itemLen Cat r q := by omega
  have hsh₀ : ¬ Record.SharedLeaf K r q := fun hs => by
    obtain ⟨c, o, he, -⟩ := hs.1
    exact hsh ((h.shared q ⟨c, o, he⟩ ⟨p, x, hx⟩).mpr hs)
  obtain ⟨C₁, hC₁, h1⟩ := h.block_back hb hq₀ hn hB₁
  obtain ⟨C₂, hC₂, h2⟩ := h.block_back hb hq₀ hn hB₂
  have hold := hr.chains q hqr hsh₀ ⟨p, _, wOcc_of_wBlockAt Cat K hqr hC₁ hp⟩ C₁ C₂ hC₁ hC₂
  have hm : Record.WChainLinked Cat K R q (Record.mergeFwdB R fB fD mF φ Gn inh cap q C₁)
      (Record.mergeFwdB R fB fD mF φ Gn inh cap q C₂) :=
    eqvGen_of_map_steps (Record.mergeFwdB R fB fD mF φ Gn inh cap q) (fun a b hab => h.step_fwd hb hq₀ hn hab.1 hab.2.1 hab.2.2) hold
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ hm (Relation.EqvGen.symm _ _ h2))

/-- **Two faces merged into one keep the runs of the diagram**, with the occurrences of the merged content. -/
theorem Record.FaceMerge.plusRunInvW_blocks (hr : PlusRunInvW Cat K r)
    (hocc : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ∀ (p : ℕ) (u : ℕ × ℕ),
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF))
        (Cat.flatAddr r.program q) p u →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (β u)) : PlusRunInvW Cat K R :=
  h.plusRunInvW hr (h.chains hb hr) hocc

end Chains

end SymPlGH.Paper.Section14Record
