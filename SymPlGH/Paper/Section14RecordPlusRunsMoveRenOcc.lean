module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSubBlocks

/-!
# Occurrences in renamed contents (Lemma 14.40, the occurrences after an extension of the program)

When the program of a record is extended, the expansion of an old content is the old one renamed (`extRen`). Its
occurrences of an old node, their letters and the steps of its chains are the old ones (`occAt_extRen`,
`blockLetter_extRen`, `chainStep_extRen`); a new node, whose address in the expansion is new, does not occur in it
(`occAt_extRen_new`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P}

section Ext

variable {r r' : Record}
  (hE : Cat.FlatExt r.program r'.program)
include hE

theorem extRen_prog : ProgRename (Cat.plusProgram r.program) (Cat.plusProgram r'.program) (extRen Cat r r') :=
  PlusCatalogue.plusProgram_progRename _ hE

theorem extRen_flat {q : ℕ} (hq : q < r.program.length) :
    extRen Cat r r' (Cat.flatAddr r.program q) = Cat.flatAddr r'.program q :=
  PlusCatalogue.plusRen_flatAddr _ hE q hq

theorem occAt_extRen {q : ℕ} (hq : q < r.program.length) (c : CExpr P.R.signature) (B : OccBlock) :
    OccAt (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) (Cat.flatAddr r'.program q) B ↔
      OccAt (Cat.plusProgram r.program) c (Cat.flatAddr r.program q) B := by
  rw [← extRen_flat hE hq]; exact occAt_progRename (extRen_prog hE) c _ B

theorem blockLetter_extRen {q : ℕ} (hq : q < r.program.length) (B : OccBlock) (p : ℕ) :
    blockLetter (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) B p =
      blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p := by
  rw [← extRen_flat hE hq]; exact blockLetter_progRename (extRen_prog hE) _ B p

theorem chainStep_extRen {q : ℕ} (hq : q < r.program.length) (c : CExpr P.R.signature) (B B' : OccBlock) :
    ChainStep (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) (Cat.flatAddr r'.program q) B B' ↔
      ChainStep (Cat.plusProgram r.program) c (Cat.flatAddr r.program q) B B' := by
  rw [← extRen_flat hE hq]; exact chainStep_progRename (extRen_prog hE) c _ B B'

/-- **A new node does not occur in a renamed old content.** -/
theorem occAt_extRen_new (hNew : Cat.FlatNew) (hB : Backward r.program)
    (hmore : ∃ more, r'.program = r.program ++ more) {q : ℕ} (hnew : r.program.length ≤ q)
    (hq : q < r'.program.length) (c : CExpr P.R.signature) (B : OccBlock) :
    ¬ OccAt (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) (Cat.flatAddr r'.program q) B := by
  refine occAt_renameP_absent (extRen_prog hE) (fun a => ?_) c B
  obtain ⟨more, hm⟩ := hmore
  have hlow : (Cat.flat r.program).length ≤ Cat.flatAddr r'.program q := by
    have := hNew r.program more hB q hnew (by rw [hm] at hq; simpa using hq)
    rw [← hm] at this; exact this
  exact plusRen_ne_new Cat hE hlow (Cat.flatAddr_lt r'.program q hq)

end Ext

/-! ## The occurrences at the target, renamed -/

section Cover

variable {ws ws' : WordProgram} {σ : ℕ → ℕ} (hR : ProgRename (Cat.plusProgram ws) (Cat.plusProgram ws') σ)
include hR

theorem plen_ren (w : ℕ × Bool) : Cat.plen ws' (renamePort σ w) = Cat.plen ws w := by
  unfold PlusCatalogue.plen; rw [portWordAt_rename _ _ σ (word_progRename hR w.1)]

theorem pLen_ren (L : List (ℕ × Bool)) : Cat.pLen ws' (L.map (renamePort σ)) = Cat.pLen ws L := by
  unfold PlusCatalogue.pLen; rw [List.map_map]; congr 1
  exact List.map_congr_left fun w _ => plen_ren hR w

theorem qLen_ren (Q : ℕ) : Cat.qLen ws' (σ Q) = Cat.qLen ws Q := by
  unfold PlusCatalogue.qLen; rw [word_progRename hR]

/-- **The occurrences at the target stand at the ports, renamed.** -/
theorem tgtCover_ren {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} (h : TgtCover Cat ws c W Q) :
    TgtCover Cat ws' (renameP σ c) (W.map (renamePort σ)) (σ Q) := by
  intro B hB hQ j hadj hj
  have hq := qLen_ren hR Q
  have hB' : OccAtO Cat ws c 0 Q B := (occAt_progRename hR c Q B).mp hB
  have htgt : tgtL (Cat.plusProgram ws') (renameP σ c) 0 = tgtL (Cat.plusProgram ws) c 0 := by
    unfold tgtL; rw [runTgt_progRename hR]
  rw [hq] at hQ hadj
  obtain ⟨L, w, R, kd, ⟨hW, hk, hTB, hlet⟩, hpos⟩ := h B hB' hQ j hadj (fun p hp => by
    have := hj p (by rw [hq]; exact hp)
    rw [htgt, blockLetter_progRename hR] at this; exact this)
  refine ⟨L.map (renamePort σ), renamePort σ w, R.map (renamePort σ), kd,
    ⟨by rw [hW]; simp, by rw [portOccs_progRename hR]; exact hk, (occAt_progRename hR c Q B).mpr hTB,
      fun p hp => ?_⟩, fun p hp => ?_⟩
  · rw [hq] at hp
    rw [htgt, pLen_ren hR, blockLetter_progRename hR]
    unfold PlusCatalogue.occPos; rw [hq]
    exact hlet p hp
  · rw [hq] at hp
    rw [pLen_ren hR]
    unfold PlusCatalogue.occPos; rw [hq]
    exact hpos p hp

end Cover

/-! ## The covers of the ports, renamed -/

section Covers

variable {K : RecordKit} {r : Record} {ws' : WordProgram} {σ : ℕ → ℕ}
  (hR : ProgRename (Cat.plusProgram r.program) (Cat.plusProgram ws') σ) {q : ℕ} (hq : q < r.program.length)
  (hflat : σ (Cat.flatAddr r.program q) = Cat.flatAddr ws' q)
include hR hq hflat

theorem occPos_ren (kd : ℕ × Bool) (p : ℕ) :
    Cat.occPos ws' (Cat.flatAddr ws' q) kd p = occPos (Record.itemLen Cat r q) kd p := by
  unfold PlusCatalogue.occPos occPos
  rw [← hflat, qLen_ren hR, show Cat.qLen r.program (Cat.flatAddr r.program q) = Record.itemLen Cat r q from
    (itemLen_eq_qLen hq).symm]

theorem split_ren {W₀ L' R' : List (ℕ × Bool)} {w' : ℕ × Bool} (hW : W₀.map (renamePort σ) = L' ++ w' :: R')
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws') (Cat.flatAddr ws' q) w') :
    ∃ L₀ w₀ R₀, W₀ = L₀ ++ w₀ :: R₀ ∧ Cat.pLen ws' L' = Cat.pLen r.program L₀ ∧
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w₀ := by
  obtain ⟨L₀, R₀', rfl, h1, h2⟩ := List.map_eq_append_iff.mp hW
  obtain ⟨w₀, R₀, rfl, h3, -⟩ := List.map_eq_cons_iff.mp h2
  refine ⟨L₀, w₀, R₀, rfl, by rw [← h1, pLen_ren hR], ?_⟩
  rw [← h3, ← hflat, portOccs_progRename hR] at hk; exact hk

/-- **The cover of the ports of an old target, renamed, as blocks.** -/
theorem slotOcc_portCoverB {W₀ : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotOcc Cat K r W₀ S T) : Record.PortCoverB Cat K r ws' q (W₀.map (renamePort σ)) S T := by
  intro hpos L' w' R' hW kd hk
  obtain ⟨L₀, w₀, R₀, rfl, hL, hk₀⟩ := split_ren hR hq hflat hW hk
  rcases h.2.2 q hq hpos L₀ w₀ R₀ rfl kd hk₀ with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX, hT⟩
  · exact .inl ⟨κ, c, sd, hs, fun p hp => by rw [hL, occPos_ren hR hq hflat]; exact hS p hp⟩
  · exact .inr ⟨f, X, hX, fun p hp => by rw [hL, occPos_ren hR hq hflat]; exact hT p hp⟩

/-- **The cover of the ports of an old target, renamed, letter by letter.** -/
theorem slotOcc_portCover {W₀ : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotOcc Cat K r W₀ S T) (hT : Record.SlotLinked Cat K r S T) :
    Record.PortCover Cat K r ws' q (W₀.map (renamePort σ)) T := by
  intro L' w' R' hW kd hk p hp
  obtain ⟨L₀, w₀, R₀, rfl, hL, hk₀⟩ := split_ren hR hq hflat hW hk
  rw [hL, occPos_ren hR hq hflat]
  rcases h.wOcc hT hq (by omega) rfl hk₀ with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX, hX'⟩
  · obtain ⟨t, ht, hy, hl⟩ := hS p hp
    exact ⟨_, t, hy, ht, hl⟩
  · refine ⟨WPos.content f (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) X p), _,
      ⟨hX.1, (occLetter_iff _ _ _ _ _).mpr ⟨by rw [itemLen_eq_qLen hq] at hp; exact hp, X, hX.2, rfl⟩⟩,
      hX' p hp, Relation.EqvGen.refl _⟩

end Covers

end SymPlGH.Paper.Section14Record
