module

public import SymPlGH.Even.Direct.GatherLeafChord
public import SymPlGH.Even.Direct.ChordGatherLabels

/-!
# The born leaf-labelled words of the gather of the interior of a chord: letters, letter nodes and names

See Theorem 14.10 and Lemma 14.23. The born leaf-labelled word of a gathered owner reads the letter
of the current of its
vacuum, the word of the born wire (`ReplayTable.FoldedExtraction.ownerBornLeaf_map`); its label is the address of a
letter node of that letter, which every later program keeps, the program of the gather of the owner being the program
after the fusion followed by the nodes of the ungluing (`ReplayTable.FoldedExtraction.ownerBornLeaf_forward`). For the
interior of a chord, on one disk or two: `chordBornLeaf_map_one`, `chordBornLeaf_map_two`, `chordBornLeaf_forward_one`,
`chordBornLeaf_forward_two`; the born wires are named by the slot `0` of a step from the step `8` on
(`ReplayTable.FoldedExtraction.chordBornLeaf_names`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The program of the gather of an owner whose vacuum leaves**: the program after the fusion of its disk, followed
by the nodes of the ungluing; the exit writes no node. -/
theorem ownerGatherD_prog (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) {ω : ℕ} (hfa : (X.fusedNode D.m O IO Bd).2.fa = some ω) :
    (X.ownerGatherD M D d b kk O rest IO Bd).1.m.1 = (X.fuseWrite D.m O IO Bd).1 ++
      unglueWords (X.fuseWrite D.m O IO Bd) ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true) := by
  simp only [ownerGatherD, hfa]
  rfl

variable {X} in
/-- **The gather of an owner extends the word program.** -/
theorem ownerGatherD_progExt {M : LiveMap} {D : ClearData} (hW : D.Written T M) {O rest : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) (d b kk : ℕ) :
    ∃ more : WordProgram, (X.ownerGatherD M D d b kk O rest IO Bd).1.m.1 = D.m.1 ++ more := by
  obtain ⟨more, hm⟩ := H.prog_ext hW
  cases hfa : (X.fusedNode D.m O IO Bd).2.fa with
  | none => exact ⟨more, by simp only [ownerGatherD, hfa]; exact hm⟩
  | some ω =>
    refine ⟨more ++ unglueWords (X.fuseWrite D.m O IO Bd) ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true), ?_⟩
    rw [X.ownerGatherD_prog M D d b kk O rest IO Bd hfa, ← List.append_assoc]
    exact congrArg (· ++ _) hm

variable {X} in
/-- **The born leaf-labelled word of a gathered owner reads the word of its born wire** (Theorem 14.10 and Lemma 14.34):
the letter of the current of the vacuum. -/
theorem ownerBornLeaf_map {M : LiveMap} {D : ClearData} (hW : D.Written T M) {O rest : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) (b kk : ℕ) :
    (X.ownerBornLeaf D b kk O IO Bd).map (fun p => (p.1, p.2.map Prod.fst)) = X.ownerBorn D b kk O IO Bd := by
  cases hfa : (X.fusedNode D.m O IO Bd).2.fa with
  | none => simp only [ownerBornLeaf, ownerBorn, hfa, List.map_nil]
  | some ω =>
    obtain ⟨-, -, -, -, -, yWord, -⟩ := H.lastFactor hW hfa
    simp only [ownerBornLeaf, ownerBorn, hfa, List.map_cons, List.map_nil, unglueLeaf]
    rw [show (X.fuseWrite D.m O IO Bd).1.word ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true) =
      [(X.vacLetter ω,true)] from yWord]
    rfl

/-- **The born leaf-labelled word of a gathered owner reads a letter node of its letter** (Theorem 14.10 and
Lemma 14.34) in the program after the gather of the owner and in every extension of it. -/
theorem ownerBornLeaf_forward (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : ∀ p ∈ X.ownerBornLeaf D b kk O IO Bd, ∀ t ∈ p.2, ∀ more : WordProgram,
      ((X.ownerGatherD M D d b kk O rest IO Bd).1.m.1 ++ more).getD t.2.1 .empty = .letter t.1.1 t.1.2 := by
  intro p hp t ht more
  cases hfa : (X.fusedNode D.m O IO Bd).2.fa with
  | none => simp [ownerBornLeaf, hfa] at hp
  | some ω =>
    simp only [ownerBornLeaf, hfa, List.mem_singleton] at hp
    subst hp
    rw [X.ownerGatherD_prog M D d b kk O rest IO Bd hfa]
    exact unglueLeaf_forward _ _ more t ht

/-- **The born wires of the gather of the interior of a chord are named from the step `8` on**: by the slot `0` of a
step. -/
theorem chordBornLeaf_names (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    ∀ p ∈ X.chordBornLeaf M D d b u w O rest IO, ∃ k, 8 ≤ k ∧ p.1 = sweepName b k 0 := by
  intro p hp
  unfold chordBornLeaf at hp
  split_ifs at hp
  · exact ⟨8, le_rfl, X.ownerBornLeaf_names _ _ _ _ _ _ p hp⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact ⟨8, le_rfl, X.ownerBornLeaf_names _ _ _ _ _ _ p hp⟩
    · refine ⟨_, ?_, X.ownerBornLeaf_names _ _ _ _ _ _ p hp⟩
      rcases X.ownerGatherD_snd M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u)
        [(w,true)] with h | h <;> omega

variable {X} in
/-- **The disk on `u` after the gather of the owner on `w`** (Section 14): the data after that gather are
written, and the disk on `u` is a disk the gather fuses on them beside the other old nodes after it. -/
theorem chordGather_two_disk {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    {Ou Ow rest : List MacroVertex} {IOu IOw : List ℕ} (Hw : X.DiskFuse M D Ow (Ou ++ rest) IOw [(w,true)])
    (Hu₁ : X.DiskFuse M (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]) Ou
      (rest ++ [X.fusedOwner D.m Ow IOw [(w,true)]]) IOu [(u,false)]) :
    (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1.Written T M ∧
      X.DiskFuse M (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1 Ou
        (X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)]) IOu [(u,false)] := by
  cases hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa with
  | none =>
    have hgw : X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] =
        (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)], 8) := by simp only [ownerGatherD, hfw]
    have hrest : X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)] =
        rest ++ [X.fusedOwner D.m Ow IOw [(w,true)]] := by simp only [ownerRest, hfw]
    rw [hgw, hrest]
    exact ⟨((GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word))
      fun _ _ _ => entranceLabel_of_nil rfl).fuseDisk Hw).written, Hu₁⟩
  | some ωw =>
    obtain ⟨W₃, Hu₃, -⟩ := chordGather_two_exitDisk S wf₀ slots₀ bg C Hw Hu₁ hfw
    exact ⟨W₃, Hu₃⟩

variable {X} in
/-- **The born leaf-labelled words of the gather of the interior of a chord on one disk read its born words.** -/
theorem chordBornLeaf_map_one {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) {d : ℕ} (bg : M.WhiteBigonAt d)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (link : NamesLinked Oold u w) (disk : DiskOn Oold [u, w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) :
    (X.chordBornLeaf M D d b u w Oold rest IO).map (fun p => (p.1, p.2.map Prod.fst)) =
      X.chordBorn M D d b u w Oold rest IO := by
  have H := X.chordFuse_one S.written S.faces bg C kinds recNodes opp based oldP link disk hold
  simp only [chordBornLeaf, chordBorn, link, ↓reduceIte]
  exact ownerBornLeaf_map S.written H b 8

variable {X} in
/-- **The born leaf-labelled words of the gather of the interior of a chord on two disks read its born words.** -/
theorem chordBornLeaf_map_two {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (hl : ¬ NamesLinked Oold u w) (split : Oold.Perm (linkedPart Oold u ++ unlinkedPart Oold u))
    (ioSplit : IO.Perm (linkedNames IO Oold u ++ unlinkedNames IO Oold u))
    (portsU : (portList (linkedPart Oold u)).Perm (linkedNames IO Oold u ++ (linkedNames IO Oold u ++ [u])))
    (portsW : (portList (unlinkedPart Oold u)).Perm
      (unlinkedNames IO Oold u ++ (unlinkedNames IO Oold u ++ [w])))
    (du : DiskOn (linkedPart Oold u) [u]) (dw : DiskOn (unlinkedPart Oold u) [w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) :
    (X.chordBornLeaf M D d b u w Oold rest IO).map (fun p => (p.1, p.2.map Prod.fst)) =
      X.chordBorn M D d b u w Oold rest IO := by
  obtain ⟨Hw, Hu₁⟩ := chordFuse_two_after S.written bg C kinds recNodes opp based oldP split ioSplit portsU portsW du
    dw hold
  obtain ⟨W₂, H₂⟩ := chordGather_two_disk S wf₀ slots₀ bg C Hw Hu₁
  simp only [chordBornLeaf, chordBorn, hl, ↓reduceIte, chordBornTwoLeaf, chordBornTwo, List.map_append]
  rw [ownerBornLeaf_map S.written Hw b 8, ownerBornLeaf_map W₂ H₂ b _]

/-- **The born leaf-labelled words of the gather of the interior of a chord on one disk read letter nodes of their
letters** in the program after the gather and in every extension of it. -/
theorem chordBornLeaf_forward_one (M : LiveMap) (D : ClearData) (d b u w : ℕ) (Oold rest : List MacroVertex)
    (IO : List ℕ) (link : NamesLinked Oold u w) :
    ∀ p ∈ X.chordBornLeaf M D d b u w Oold rest IO, ∀ t ∈ p.2, ∀ more : WordProgram,
      ((X.chordGatherPre M D d b u w Oold rest IO).1.m.1 ++ more).getD t.2.1 .empty = .letter t.1.1 t.1.2 := by
  simp only [chordBornLeaf, chordGatherPre, link, ↓reduceIte]
  exact X.ownerBornLeaf_forward M D d b 8 Oold rest IO _

variable {X} in
/-- **The born leaf-labelled words of the gather of the interior of a chord on two disks read letter nodes of their
letters** in the program after the gather and in every extension of it: the gather of the owner on `u` extends the
program after the gather of the owner on `w`. -/
theorem chordBornLeaf_forward_two {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (hl : ¬ NamesLinked Oold u w) (split : Oold.Perm (linkedPart Oold u ++ unlinkedPart Oold u))
    (ioSplit : IO.Perm (linkedNames IO Oold u ++ unlinkedNames IO Oold u))
    (portsU : (portList (linkedPart Oold u)).Perm (linkedNames IO Oold u ++ (linkedNames IO Oold u ++ [u])))
    (portsW : (portList (unlinkedPart Oold u)).Perm
      (unlinkedNames IO Oold u ++ (unlinkedNames IO Oold u ++ [w])))
    (du : DiskOn (linkedPart Oold u) [u]) (dw : DiskOn (unlinkedPart Oold u) [w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) :
    ∀ p ∈ X.chordBornLeaf M D d b u w Oold rest IO, ∀ t ∈ p.2, ∀ more : WordProgram,
      ((X.chordGatherPre M D d b u w Oold rest IO).1.m.1 ++ more).getD t.2.1 .empty = .letter t.1.1 t.1.2 := by
  obtain ⟨Hw, Hu₁⟩ := chordFuse_two_after S.written bg C kinds recNodes opp based oldP split ioSplit portsU portsW du
    dw hold
  obtain ⟨W₂, H₂⟩ := chordGather_two_disk S wf₀ slots₀ bg C Hw Hu₁
  simp only [chordBornLeaf, chordGatherPre, hl, ↓reduceIte, chordBornTwoLeaf, chordGatherTwo]
  intro p hp t ht more
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨more₂, h₂⟩ := ownerGatherD_progExt W₂ H₂ d b
      (X.ownerGatherD M D d b 8 (unlinkedPart Oold u) (linkedPart Oold u ++ rest) (unlinkedNames IO Oold u)
        [(w,true)]).2
    rw [h₂, List.append_assoc]
    exact X.ownerBornLeaf_forward M D d b 8 _ _ _ _ p hp t ht _
  · exact X.ownerBornLeaf_forward M _ d b _ _ _ _ _ p hp t ht more

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
