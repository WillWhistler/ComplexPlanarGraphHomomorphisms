module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupPortCovers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivFresh
public import SymPlGH.Paper.Section14RecordPlusRunsCupSubGeneric

/-!
# The occurrence and chain data of a chain of placed cups (Lemma 14.8, Lemma 14.40)

A subdivision by cups and a crossing (`Record.CupSub`) whose content at `fa` is a content `X'` with a chain of placed
cups on the ports `W₁ Wc W₂` (`Record.CupChain`) has the occurrence data of such a subdivision (`Record.CupOcc`),
with `Wd` the dual ports of the cups (`Record.CupChain.cupOcc`): an occurrence of the content with its cups is
chained to one of `X'` or stands at the target (`fresh_chainE`), and the ports of the moved letters, their duals and
the node `Y` of the new crossing are covered by the runs of the moved letters (`portCover_of_portCoverB`,
`portCover_dual`, `portCover_cat`).

When the two records share their program and expressions (`Record.cupChain_of_chain_same`), the chain data that
compare the two programs hold at once: the old nodes keep their lengths and letters, the content `X'` is the old
content, the faces away from `fa` keep their occurrences and steps, and no node is new.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Occ

variable {r r' : Record} {fa fW u L K₀ Y A : ℕ} {X' : CExpr P.R.signature} {W₁ Wc W₂ : List (ℕ × Bool)}
  {ss : List PlusCatalogue.CupData} {delay : ℕ → ℕ}

/-- **The occurrence data of a chain of placed cups**, from its chain data. -/
theorem Record.CupChain.cupOcc
    (H : Record.CupSub Cat K r r' fa fW u L K₀ Y A (Cat.traceR r'.program (Cat.plusProgram r'.program) X' ss)
      (Cat.cupFwdR r'.program (Cat.plusProgram r'.program) X' ss))
    (C : Record.CupChain Cat K r r' fa fW u L K₀ Y A X' W₁ Wc W₂ delay) :
    Record.CupOcc Cat K r r' fa fW u L K₀ Y A (Cat.traceR r'.program (Cat.plusProgram r'.program) X' ss)
      W₁ Wc (dualPorts Wc) W₂ delay := by
  have hqlt : ∀ q < r.program.length, q < r'.program.length := fun q hq => lt_of_lt_of_le hq C.lenLe
  have hqlen : ∀ q < r.program.length, Cat.qLen r'.program (Cat.flatAddr r'.program q) = Record.itemLen Cat r q :=
    fun q hq => (itemLen_eq_qLen (Cat := Cat) (r := r') (hqlt q hq)).symm.trans (C.itemLen q hq)
  have hlinkM : Record.SlotLinked Cat K r (Record.movedS Cat r fW u L) (Record.movedT Cat K r fW u L) := by
    unfold Record.movedT Record.movedS
    rw [List.map_take, List.map_drop]
    exact slotLinked_drop_take (slotLinked_reading H.hfW (H.tgtLen fW H.hfW)) u _
  have hcC : ∀ q, q + delay q < r.program.length →
      Record.PortCover Cat K r r'.program q Wc (Record.movedT Cat K r fW u L) :=
    fun q hO => portCover_of_portCoverB (r := r) (by omega) (C.coverC q hO) hlinkM
  have hcF : ∀ q, q + delay q < r.program.length →
      Record.PortCover Cat K r r'.program q [(Cat.flatAddr r'.program Y, false)] (Record.movedT Cat K r fW u L) :=
    fun q hO => portCover_cat (hqlen q (by omega)) (C.ycatR q hO) (hcC q hO)
  exact
    { lenLe := C.lenLe
      itemLen := C.itemLen
      letterEq := C.letterEq
      occO := fun f hf hne q hq B h => (C.blockO f hf hne q hq B).mp h
      fresh := fun q hq hpos => by
        rw [C.tagA]
        refine fresh_chainE (by rw [hqlen q hq]; exact hpos) fun B hB' => ⟨(C.blockA q hq B).mp hB', fun p => ?_⟩
        rw [← C.letterEq q hq B p]
        exact traceR_block_old hB' p
      lenW₁ := C.lenW₁
      lenWc := C.lenWc
      lenWd := by rw [pLen_dualPorts]; exact C.lenWc
      coverA := fun q hq => portCover_of_portCoverB (r := r) hq (C.coverA q hq)
        (slotLinked_reading H.hfa (H.tgtLen fa H.hfa))
      coverC := hcC
      coverD := fun q hO => portCover_dual (hqlen q (by omega)) (hcC q hO) (by rw [H.length_movedT, C.lenWc])
      coverF := fun _ q hO => by rw [C.dualFar]; exact hcF q hO
      coverN := fun hY q hO => by
        rw [C.dualNear]
        have hL : (Record.movedT Cat K r fW u L).length = Cat.pLen r'.program [(Cat.flatAddr r'.program Y, false)] := by
          rw [H.length_movedT, ← H.lenY hY, itemLen_eq_qLen C.hY]
          simp [PlusCatalogue.pLen, plen_eq]
        exact portCover_dual (hqlen q (by omega)) (hcF q hO) hL
      sideO := fun q hq κ c kd hκ h => (C.sideB q hq κ c kd hκ).mp h }

end Occ

section Same

variable {r r' : Record} {fa fW u L K₀ Y A : ℕ} {W₁ Wc W₂ : List (ℕ × Bool)}

/-- **The chain data of a chain of placed cups over the same program and expressions**: the content `X'` is the old
content, and the data that compare the two programs hold at once; the nodes `q` with `r.program.length ≤ q + delay q`
are the new ones. -/
theorem Record.cupChain_of_chain_same (delay : ℕ → ℕ) (hp : r'.program = r.program)
    (hold : ∀ f < r.faces.length, f ≠ fa → Record.tagF Cat K r' f = Record.tagF Cat K r f)
    (htagA : Record.tagF Cat K r' fa = Cat.chainE r.program (Record.tagF Cat K r fa) (cupSeq W₁ Wc W₂ Wc.length))
    (tgtCov : ∀ q < r.program.length, TgtCover Cat r.program (Record.tagF Cat K r fa) (W₁ ++ W₂)
      (Cat.flatAddr r.program q))
    (lenW₁ : Cat.pLen r.program W₁ = A) (lenWc : Cat.pLen r.program Wc = L)
    (coverA : ∀ q < r.program.length, Record.PortCoverB Cat K r r.program q (W₁ ++ W₂) (Record.readingSlots Cat r fa)
      ((Record.tgtF Cat K r fa).map (WPos.content fa)))
    (coverC : ∀ q, q + delay q < r.program.length →
      Record.PortCoverB Cat K r r.program q Wc (Record.movedS Cat r fW u L) (Record.movedT Cat K r fW u L))
    (movedCup : ∀ q < r.program.length, 0 < Record.itemLen Cat r q → ∀ κ c sd (m : ℕ → ℕ),
      Record.SideOcc Cat r q κ c sd →
      (∀ p < Record.itemLen Cat r q, (Record.movedS Cat r fW u L)[m p]? =
        some (κ, c, occPos (Record.itemLen Cat r q) sd p)) →
      ∃ L₀ w R₀ kd', Wc = L₀ ++ w :: R₀ ∧ kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w ∧
        ∀ p < Record.itemLen Cat r q, Cat.pLen r.program L₀ + Cat.occPos r.program (Cat.flatAddr r.program q) kd' p = m p)
    (hY : Y < r.program.length)
    (dualFar : Record.sideDual r' K₀ 1 = false) (dualNear : Record.sideDual r' K₀ 0 = true)
    (ycatL : ∀ q < r.program.length, ∀ L₀ w R₀ kd', Wc = L₀ ++ w :: R₀ →
      kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w →
      (Cat.pLen r.program L₀ + kd'.1, kd'.2) ∈
        portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program Y, false))
    (ycatR : ∀ q, q + delay q < r.program.length → ∀ kd ∈ portOccs (Cat.plusProgram r.program)
        (Cat.flatAddr r.program q) (Cat.flatAddr r.program Y, false),
      ∃ L₀ w R₀ kd', Wc = L₀ ++ w :: R₀ ∧ kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w ∧
        kd = (Cat.pLen r.program L₀ + kd'.1, kd'.2))
    (sideB : ∀ q < r.program.length, ∀ κ c kd, κ ≠ K₀ → (Record.SideOcc Cat r' q κ c kd ↔ Record.SideOcc Cat r q κ c kd))
    (keyed : ∀ f < r.faces.length, ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat r f)[j]? = some (κ, c, k) → j = b + k)
    (movedWhole : ∀ j j' κ c k k', (Record.readingSlots Cat r fW)[j]? = some (κ, c, k) →
      (Record.readingSlots Cat r fW)[j']? = some (κ, c, k') → u ≤ j → j < u + L → u ≤ j' ∧ j' < u + L)
    (shared : ∀ q < r.program.length, (Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q))
    (newO : ∀ f < r.faces.length, f ≠ fa → ∀ q, r.program.length ≤ q + delay q → q < r.program.length →
      0 < Record.itemLen Cat r q → ∀ B,
      ¬ OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r' f) (Cat.flatAddr r.program q) B)
    (newX : ∀ q, r.program.length ≤ q + delay q → q < r.program.length → 0 < Record.itemLen Cat r q → ∀ B,
      ¬ OccAtO Cat r.program (Record.tagF Cat K r fa) 0 (Cat.flatAddr r.program q) B)
    (newW : ∀ q, r.program.length ≤ q + delay q → q < r.program.length → ∀ w ∈ W₁ ++ W₂,
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w = [])
    (newSide : ∀ q, r.program.length ≤ q + delay q → q < r.program.length → ∀ κ c kd,
      Record.SideOcc Cat r' q κ c kd → κ = K₀)
    (newY : ∀ q, r.program.length ≤ q + delay q → q < r.program.length →
      ∀ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program Y, false),
      ∀ kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program Y, false),
        kd = kd') :
    Record.CupChain Cat K r r' fa fW u L K₀ Y A (Record.tagF Cat K r fa) W₁ Wc W₂ delay where
  lenLe := by rw [hp]
  itemLen := fun q _ => by unfold Record.itemLen; rw [hp]
  letterEq := fun q _ B p => by rw [hp]
  blockO := fun f hf hne q _ B => by rw [hold f hf hne, hp]
  stepO := fun f hf hne q _ B B' h => by rw [hold f hf hne, hp]; exact h
  tagA := by rw [htagA, hp]
  blockA := fun q _ B => by rw [hp]; exact Iff.rfl
  stepA := fun q _ B B' h => by rw [hp]; exact h
  tgtX := by rw [hp]; rfl
  tgtCov := fun q hq => by rw [hp]; exact tgtCov q hq
  lenW₁ := by rw [hp]; exact lenW₁
  lenWc := by rw [hp]; exact lenWc
  coverA := fun q hq => by rw [hp]; exact coverA q hq
  coverC := fun q hq => by rw [hp]; exact coverC q hq
  movedCup := fun q hq hpos κ c sd m hs hm => by rw [hp]; exact movedCup q hq hpos κ c sd m hs hm
  hY := by rw [hp]; exact hY
  dualFar := dualFar
  dualNear := dualNear
  ycatL := fun q hq L₀ w R₀ kd' hW hk => by
    rw [hp] at hq hk ⊢; exact ycatL q hq L₀ w R₀ kd' hW hk
  ycatR := fun q hq kd hk => by rw [hp] at hk ⊢; exact ycatR q hq kd hk
  sideB := sideB
  keyed := keyed
  movedWhole := movedWhole
  shared := shared
  newO := fun f hf hne q hnew hq hpos => by
    rw [hp] at hq ⊢; exact newO f hf hne q hnew hq (by unfold Record.itemLen at hpos ⊢; rwa [hp] at hpos)
  newX := fun q hnew hq hpos => by
    rw [hp] at hq ⊢; exact newX q hnew hq (by unfold Record.itemLen at hpos ⊢; rwa [hp] at hpos)
  newW := fun q hnew hq => by rw [hp] at hq ⊢; exact newW q hnew hq
  newSide := fun q hnew hq => by rw [hp] at hq; exact newSide q hnew hq
  newY := fun q hnew hq => by rw [hp] at hq ⊢; exact newY q hnew hq

end Same

end SymPlGH.Paper.Section14Record
