module

public import SymPlGH.Even.Direct.GatherLeafOwner
public import SymPlGH.Even.Direct.GatherBigonTwo

/-!
# The born leaf-labelled words of the gather of the interior of a chord

See Theorem 14.10 and Lemmas 14.11 and 14.23. The wire born by the gather of an owner reads its
current by its own letter node, written
right after the fusion of the disk of the owner; its leaf-labelled word is that letter labelled by the address of the
node (`ReplayTable.FoldedExtraction.ownerBornLeaf`, and for the interior of a chord on one disk or two,
`ReplayTable.FoldedExtraction.chordBornLeaf`); its letters are those of the born wire (`map_fst_ownerBornLeaf`). The
gather of an owner carries the leaf-labelled replay when its born wire carries that word
(`ReplayTable.FoldedExtraction.leafRun_ownerGatherD`); so does the gather of the interior of a chord from the data
after the clearing, on one disk (`ReplayTable.FoldedExtraction.chordGather_one_leafRun`) or on two, the disk on `w`
then the disk on `u` (`ReplayTable.FoldedExtraction.chordFuse_two_after`,
`ReplayTable.FoldedExtraction.chordGather_two_leafRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A name carried by no pair of a list has no value in it. -/
theorem lookup_none_of_ne {β : Type} {l : List (ℕ × β)} {x : ℕ} (h : ∀ p ∈ l, p.1 ≠ x) : l.lookup x = none := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have hq : (x == q.1) = false := beq_false_of_ne fun e => h q List.mem_cons_self e.symm
    simp only [List.lookup, hq]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- A stem whose last link ends on the name `n` is its other links, then the link of its last sides on `n`. -/
theorem stem_eq_lastLink {L A : List StripLink} {r r'' n : ℕ} (h : L = A ++ [(r,r'',n,false)]) :
    L = L.dropLast ++ [(lastLinkY₁ L, lastLinkY₂ L, n, false)] := by
  subst h
  simp [lastLinkY₁, lastLinkY₂]

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The leaf-labelled word of the wire born by the gather of one owner** (Theorem 14.10 and Lemma 14.34): when the
second factor of the fused node is a vacuum, the letter of its current, labelled by the address of the letter node the
ungluing writes after the fusion; none otherwise. -/
def ownerBornLeaf (D : ClearData) (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    List (ℕ × LabelledWord) :=
  match (X.fusedNode D.m O IO Bd).2.fa with
  | none => []
  | some ω => [(sweepName b kk 0,
      unglueLeaf (X.fuseWrite D.m O IO Bd) ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true))]

/-- The leaf-labelled words of the wires born by the gather of an interior on two disks, by the steps of
`chordGatherTwo`. -/
def chordBornTwoLeaf (M : LiveMap) (D : ClearData) (d b u w : ℕ) (Ou Ow rest : List MacroVertex)
    (IOu IOw : List ℕ) : List (ℕ × LabelledWord) :=
  X.ownerBornLeaf D b 8 Ow IOw [(w, true)] ++
    X.ownerBornLeaf (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).1 b
      (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).2 Ou IOu [(u, false)]

/-- **The leaf-labelled words of the wires born by the gather of the interior of a chord**, by the cases of
`chordGatherPre`. -/
def chordBornLeaf (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    List (ℕ × LabelledWord) :=
  if NamesLinked O u w then X.ownerBornLeaf D b 8 O IO [(u, false), (w, true)]
  else X.chordBornTwoLeaf M D d b u w (linkedPart O u) (unlinkedPart O u) rest (linkedNames IO O u)
    (unlinkedNames IO O u)

/-- **The gather of an owner carries the leaf-labelled replay** (Section 14): the
fusion of its disk, and when the owner has a vacuum, the ungluing onto the born wire of the step `kk`, which carries the
leaf-labelled word of its letter node, and the exit through the stem of `Q`, nothing being prescribed on the second wire
of the exit. -/
theorem leafRun_ownerGatherD {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ}
    {B : ℕ → LabelledWord} {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc) {d : ℕ}
    (bg : M.WhiteBigonAt d) {O rest : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (H : X.DiskFuse M D O rest IO Bd)
    (hlast : D.stem (M.bigonQ d) = (D.stem (M.bigonQ d)).dropLast ++ [(lastLinkY₁ (D.stem (M.bigonQ d)),
      lastLinkY₂ (D.stem (M.bigonQ d)), legName (M.name (M.bigonQ d)), false)])
    (hf : ∀ p ∈ (X.fusedOwner D.m O IO Bd).2, M.SameFace (M.pair (M.bigonQ d)) (D.rf p.1) ∧
      M.SameFace (D.rf p.1) (M.pair (M.bigonQ d)))
    (bornR : ∀ ω, (X.fusedNode D.m O IO Bd).2.fa = some ω →
      (B (sweepName b kk 0)).map Prod.fst = [(X.vacLetter ω,true)])
    (Bl : ℕ → LabelledWord)
    (bornL : ∀ ω, (X.fusedNode D.m O IO Bd).2.fa = some ω →
      Bl (sweepName b kk 0) = unglueLeaf (X.fuseWrite D.m O IO Bd) ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true))
    (unbornL : (X.fusedNode D.m O IO Bd).2.fa ≠ none → Bl (sweepName b (kk + 1) 1) = []) :
    LeafRun T.oldLetters (SweepFrom b kk) (SweepFrom b (X.ownerGatherD M D d b kk O rest IO Bd).2) Bl D.m
      (X.ownerGatherD M D d b kk O rest IO Bd).1.m (X.ownerEvents D b kk O IO Bd) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := G.written
  have fuseRun := X.leafRun_fuseD D (NamesOK.of_wellFormed W.wf) O rest IO Bd (SweepFrom b kk) Bl
  cases hfa : (X.fusedNode D.m O IO Bd).2.fa with
  | none =>
    have hP : X.ownerGatherD M D d b kk O rest IO Bd = (X.fuseD D O rest IO Bd, kk) := by
      simp only [ownerGatherD, hfa]
    have hE : X.ownerEvents D b kk O IO Bd = [] := by simp only [ownerEvents, hfa]
    rw [hP, hE]
    exact fuseRun
  | some ω =>
    obtain ⟨hv, hx, hb, hsrc, htgt, yWord, -, -, -, -⟩ := H.lastFactor G.written hfa
    have G₁ := G.fuseDisk H
    have gv := H.fusedGather G.written
    have hold₁ : (X.fuseD D O rest IO Bd).old.Perm (X.fusedOwner D.m O IO Bd :: rest) := List.perm_append_comm
    have run₂ := leafRun_exitOwner G₁ bg _ _ _ hlast (X.fusedOwner D.m O IO Bd) rest hold₁ hv gv hx hb hsrc htgt
      yWord hf (bornR ω hfa) Bl (bornL ω hfa) (unbornL (by rw [hfa]; exact Option.some_ne_none ω))
    have hP : X.ownerGatherD M D d b kk O rest IO Bd = (T.exitD M (unglueD (X.fuseD D O rest IO Bd)
        (X.fusedOwner D.m O IO Bd) rest (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb)
        (X.fusedNode D.m O IO Bd).2.map (X.currentCup ω) ω (X.fuseF D.m O IO Bd).e₀
        ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true) (sweepName b kk 0) (M.pair (M.bigonQ d)))
        (M.bigonQ d) (D.stem (M.bigonQ d)).dropLast (lastLinkY₁ (D.stem (M.bigonQ d)))
        (lastLinkY₂ (D.stem (M.bigonQ d))) ω (sweepName b kk 0) (sweepName b (kk + 1) 0)
        (sweepName b (kk + 1) 1), kk + 2) := by
      simp only [ownerGatherD, hfa]
    have hE : X.ownerEvents D b kk O IO Bd = exitEvents (sweepName b kk 0) 1 (sweepName b (kk + 1) 1) := by
      simp only [ownerEvents, hfa]
    rw [hP, hE]
    exact (fuseRun.trans run₂).congrE (List.nil_append _)

/-- **The gather of the interior of a chord on one disk carries the leaf-labelled replay**
(Section 14): from the data after the clearing, the fusion of the disk and, when the owner has a vacuum, its
ungluing onto the born wire of the step `8` and its exit; the words prescribed on the later steps are the born
leaf-labelled words of the gather. -/
theorem chordGather_one_leafRun {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (link : NamesLinked Oold u w) (disk : DiskOn Oold [u, w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) :
    LeafRun T.oldLetters (SweepFrom b 8) (SweepFrom b (X.chordGatherPre M D d b u w Oold rest IO).2.1)
      (fun x => ((X.chordBornLeaf M D d b u w Oold rest IO).lookup x).getD []) D.m
      (X.chordGatherPre M D d b u w Oold rest IO).1.m (X.chordEvents M D d b u w Oold rest IO) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  obtain ⟨⟨fu, fu'⟩, ⟨fw, fw'⟩⟩ := chordSides_face S.written S.faces bg C
  have H := X.chordFuse_one S.written S.faces bg C kinds recNodes opp based oldP link disk hold
  have row := H.row S.written
  set Bd : List (ℕ × Bool) := [(u,false),(w,true)] with hBd
  have hP : X.chordGatherPre M D d b u w Oold rest IO = ((X.ownerGatherD M D d b 8 Oold rest IO Bd).1,
      (X.ownerGatherD M D d b 8 Oold rest IO Bd).2, [X.ownerAfter D b 8 Oold rest IO Bd]) := by
    simp only [chordGatherPre, link, ↓reduceIte, hBd]
  have hE : X.chordEvents M D d b u w Oold rest IO = X.ownerEvents D b 8 Oold IO Bd := by
    simp only [chordEvents, link, ↓reduceIte, hBd]
  have hB : X.chordBornLeaf M D d b u w Oold rest IO = X.ownerBornLeaf D b 8 Oold IO Bd := by
    simp only [chordBornLeaf, link, ↓reduceIte, hBd]
  rw [hP, hE, hB]
  have hlast : D.stem (M.bigonQ d) = (D.stem (M.bigonQ d)).dropLast ++ [(lastLinkY₁ (D.stem (M.bigonQ d)),
      lastLinkY₂ (D.stem (M.bigonQ d)), legName (M.name (M.bigonQ d)), false)] := by
    rw [C.stemQ]
    simp [lastLinkY₁, lastLinkY₂]
  have hf : ∀ p ∈ (X.fusedOwner D.m Oold IO Bd).2, M.SameFace (M.pair (M.bigonQ d)) (D.rf p.1) ∧
      M.SameFace (D.rf p.1) (M.pair (M.bigonQ d)) := by
    rw [row]
    intro p hp
    simp only [hBd, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨fu, fu'⟩
    · exact ⟨fw, fw'⟩
  have ne89 : (sweepName b (8 + 1) 1 == sweepName b 8 0) = false := beq_false_of_ne fun h => by
    have := (sweepName_injective b h).1; omega
  cases hfa : (X.fusedNode D.m Oold IO Bd).2.fa with
  | none =>
    have empty₀ : ∀ k j, k < 8 → entranceLabel (fun _ => ([] : Word)) (sweepName b k j) = [] := fun _ _ _ =>
      entranceLabel_of_nil rfl
    have G := GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word)) empty₀
    exact X.leafRun_ownerGatherD G bg H hlast hf (fun ω h => by rw [hfa] at h; cases h) _
      (fun ω h => by rw [hfa] at h; cases h) (fun h => absurd hfa h)
  | some ω =>
    set Wb : ℕ → Word := bornWords b 8 [(X.vacLetter ω,true)] (fun _ => []) with hWb
    have born₀ : ∀ k j, k < 8 → entranceLabel Wb (sweepName b k j) = [] := fun k j hk =>
      entranceLabel_of_nil (by rw [hWb, bornWords_off j _ _ (by omega)])
    have G := GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel Wb) born₀
    have hL : X.ownerBornLeaf D b 8 Oold IO Bd = [(sweepName b 8 0,
        unglueLeaf (X.fuseWrite D.m Oold IO Bd) ((X.fuseF D.m Oold IO Bd).letter (X.vacLetter ω) true))] := by
      simp only [ownerBornLeaf, hfa]
    refine X.leafRun_ownerGatherD G bg H hlast hf (fun ω' h => ?_) _ (fun ω' h => ?_) (fun _ => ?_)
    · rw [hfa] at h
      cases h
      exact bornWords_label b 8 _ _
    · rw [hfa] at h
      cases h
      simp [hL]
    · rw [hL]
      simp only [List.lookup, ne89, Option.getD_none]

/-- The born leaf-labelled words of the gather of an owner are named by the slot `0` of its step. -/
theorem ownerBornLeaf_names (D : ClearData) (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : ∀ p ∈ X.ownerBornLeaf D b kk O IO Bd, p.1 = sweepName b kk 0 := by
  intro p hp
  unfold ownerBornLeaf at hp
  cases h : (X.fusedNode D.m O IO Bd).2.fa with
  | none => simp [h] at hp
  | some ω =>
    simp only [h, List.mem_singleton] at hp
    rw [hp]

variable {X} in
/-- **The two disks of an interior on two disks are fused in turn** (Theorem 14.10): the disk on `w` beside the disk on
`u` and the others, then the disk on `u` on the data after that fusion, beside the others and the fused owner. -/
theorem chordFuse_two_after {M : LiveMap} {D : ClearData} (hW : D.Written T M) {d : ℕ} (bg : M.WhiteBigonAt d)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    {Ou Ow : List MacroVertex} {IOu IOw : List ℕ} (split : Oold.Perm (Ou ++ Ow)) (ioSplit : IO.Perm (IOu ++ IOw))
    (portsU : (portList Ou).Perm (IOu ++ (IOu ++ [u]))) (portsW : (portList Ow).Perm (IOw ++ (IOw ++ [w])))
    (du : DiskOn Ou [u]) (dw : DiskOn Ow [w]) {rest : List MacroVertex} (hold : D.old.Perm (Oold ++ rest)) :
    X.DiskFuse M D Ow (Ou ++ rest) IOw [(w,true)] ∧
      X.DiskFuse M (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]) Ou (rest ++ [X.fusedOwner D.m Ow IOw [(w,true)]]) IOu
        [(u,false)] := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have nd := chordAt_names_nodup T W bg C
  have ndIO : IO.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have uIO : u ∉ IO := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ h)
  have ndUW : (IOu ++ IOw).Nodup := ioSplit.nodup_iff.mp ndIO
  have apart : ∀ e ∈ IOu ++ [(u,false)].map Prod.fst, e ∉ IOw := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact fun h' => (List.nodup_append.mp ndUW).2.2 e h e h' rfl
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      exact fun h' => uIO (ioSplit.symm.subset (List.mem_append_right _ h'))
  obtain ⟨Hw, Hu⟩ := X.chordFuse_two hW bg C kinds recNodes opp based oldP split ioSplit portsU portsW du dw hold
  exact ⟨Hw, DiskFuse.afterFuse hW Hw Hu apart⟩

/-- **The gather of the interior of a chord on two disks carries the leaf-labelled replay**
(Section 14): from the data after the clearing, the gather of the owner on `w` at the step `8`, then that of
the owner on `u` at the step after it; the words prescribed on the later steps are the born leaf-labelled words of the
gather. -/
theorem chordGather_two_leafRun {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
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
    LeafRun T.oldLetters (SweepFrom b 8) (SweepFrom b (X.chordGatherPre M D d b u w Oold rest IO).2.1)
      (fun x => ((X.chordBornLeaf M D d b u w Oold rest IO).lookup x).getD []) D.m
      (X.chordGatherPre M D d b u w Oold rest IO).1.m (X.chordEvents M D d b u w Oold rest IO) := by
  have hP : X.chordGatherPre M D d b u w Oold rest IO = X.chordGatherTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordGatherPre, hl, ↓reduceIte]
  have hE : X.chordEvents M D d b u w Oold rest IO = X.chordEventsTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordEvents, hl, ↓reduceIte]
  have hB : X.chordBornLeaf M D d b u w Oold rest IO = X.chordBornTwoLeaf M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordBornLeaf, hl, ↓reduceIte]
  rw [hP, hE, hB]
  obtain ⟨Hw, Hu₁⟩ := chordFuse_two_after S.written bg C kinds recNodes opp based oldP split ioSplit portsU portsW du
    dw hold
  set Ou := linkedPart Oold u with hOu
  set Ow := unlinkedPart Oold u with hOw
  set IOu := linkedNames IO Oold u with hIOu
  set IOw := unlinkedNames IO Oold u with hIOw
  obtain ⟨⟨fu, fu'⟩, ⟨fw, fw'⟩⟩ := chordSides_face S.written S.faces bg C
  have rowW := Hw.row S.written
  have hfW : ∀ p ∈ (X.fusedOwner D.m Ow IOw [(w,true)]).2, M.SameFace (M.pair (M.bigonQ d)) (D.rf p.1) ∧
      M.SameFace (D.rf p.1) (M.pair (M.bigonQ d)) := by
    rw [rowW]
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨fw, fw'⟩
  have hlast₀ : D.stem (M.bigonQ d) = (D.stem (M.bigonQ d)).dropLast ++ [(lastLinkY₁ (D.stem (M.bigonQ d)),
      lastLinkY₂ (D.stem (M.bigonQ d)), legName (M.name (M.bigonQ d)), false)] := by
    rw [C.stemQ]
    simp [lastLinkY₁, lastLinkY₂]
  -- the born words of the run, those of the wires of the gather
  set Wb : ℕ → Word := fun x => ((X.chordBornTwo M D d b u w Ou Ow rest IOu IOw).lookup x).getD [] with hWb
  set Bl : ℕ → LabelledWord := fun x => ((X.chordBornTwoLeaf M D d b u w Ou Ow rest IOu IOw).lookup x).getD []
    with hBl
  set gw := X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] with hgw
  set restU := X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)] with hrestU
  have twoP : X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw = ((X.ownerGatherD M gw.1 d b gw.2 Ou restU IOu
      [(u,false)]).1, (X.ownerGatherD M gw.1 d b gw.2 Ou restU IOu [(u,false)]).2,
      [X.ownerAfter D b 8 Ow (Ou ++ rest) IOw [(w,true)], X.ownerAfter gw.1 b gw.2 Ou restU IOu [(u,false)]]) := rfl
  have twoE : X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw =
      X.ownerEvents D b 8 Ow IOw [(w,true)] ++ X.ownerEvents gw.1 b gw.2 Ou IOu [(u,false)] := rfl
  rw [twoP, twoE]
  have ne : ∀ {k j k' j' : ℕ}, (k ≠ k' ∨ j ≠ j') → (sweepName b k j == sweepName b k' j') = false :=
    fun h => beq_false_of_ne fun e => by
      have := sweepName_injective b e
      rcases h with h | h
      · exact h this.1
      · exact h this.2
  have slot0 : ∀ {k k' j : ℕ}, j ≠ 0 → sweepName b k' 0 ≠ sweepName b k j := fun hj e => by
    have := (sweepName_injective b e).2; omega
  -- every born name is the slot `0` of a step
  have namesL : ∀ p ∈ X.chordBornTwoLeaf M D d b u w Ou Ow rest IOu IOw, ∃ k, p.1 = sweepName b k 0 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨_, X.ownerBornLeaf_names _ _ _ _ _ _ p hp⟩
    · exact ⟨_, X.ownerBornLeaf_names _ _ _ _ _ _ p hp⟩
  have namesW : ∀ p ∈ X.chordBornTwo M D d b u w Ou Ow rest IOu IOw, ∃ k, p.1 = sweepName b k 0 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨_, X.ownerBorn_names _ _ _ _ _ _ p hp⟩
    · exact ⟨_, X.ownerBorn_names _ _ _ _ _ _ p hp⟩
  have unbornL : ∀ k, Bl (sweepName b k 1) = [] := fun k => by
    simp only [hBl]
    rw [lookup_none_of_ne fun p hp => by
      obtain ⟨k', e⟩ := namesL p hp
      rw [e]
      exact slot0 (by omega)]
    rfl
  have unbornW : ∀ k, Wb (sweepName b k 1) = [] := fun k => by
    simp only [hWb]
    rw [lookup_none_of_ne fun p hp => by
      obtain ⟨k', e⟩ := namesW p hp
      rw [e]
      exact slot0 (by omega)]
    rfl
  have lowW : ∀ k j, k < 8 → Wb (sweepName b k j) = [] := by
    intro k j hk
    simp only [hWb]
    rw [lookup_none_of_ne fun p hp => ?_]
    · rfl
    rcases List.mem_append.mp hp with hp | hp
    · rw [X.ownerBorn_names _ _ _ _ _ _ p hp]
      intro e
      have := (sweepName_injective b e).1
      omega
    · rw [X.ownerBorn_names _ _ _ _ _ _ p hp]
      intro e
      have h₁ := (sweepName_injective b e).1
      have h₂ : 8 ≤ (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).2 := by
        rcases X.ownerGatherD_snd M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] with h | h <;> omega
      omega
  have born₀ : ∀ k j, k < 8 → entranceLabel Wb (sweepName b k j) = [] := fun k j hk =>
    entranceLabel_of_nil (lowW k j hk)
  have G₀ := GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel Wb) born₀
  cases hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa with
  | none =>
    have hgw'' : X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] =
        (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)], 8) := by simp only [ownerGatherD, hfw]
    have hgw' : gw = (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)], 8) := by rw [hgw, hgw'']
    have hrestU' : restU = rest ++ [X.fusedOwner D.m Ow IOw [(w,true)]] := by
      simp only [hrestU, ownerRest, hfw]
    have hLw : X.ownerBornLeaf D b 8 Ow IOw [(w,true)] = [] := by simp only [ownerBornLeaf, hfw]
    have hWw : X.ownerBorn D b 8 Ow IOw [(w,true)] = [] := by simp only [ownerBorn, hfw]
    have run₁ := X.leafRun_ownerGatherD G₀ bg Hw hlast₀ hfW (fun ω h => by rw [hfw] at h; cases h) Bl
      (fun ω h => by rw [hfw] at h; cases h) (fun h => absurd hfw h)
    have G₁ := G₀.fuseDisk Hw
    have W₁ : WrittenData T M (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).m D.hostIn D.legs
        (T.stemPhysical M D.root D.stem D.fringe) (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).old D.root D.stem
        D.fringe := G₁.written
    have rowU := Hu₁.row G₁.written
    have hfU : ∀ p ∈ (X.fusedOwner (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).m Ou IOu [(u,false)]).2,
        M.SameFace (M.pair (M.bigonQ d)) ((X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).rf p.1) ∧
        M.SameFace ((X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).rf p.1) (M.pair (M.bigonQ d)) := by
      rw [rowU]
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨fu, fu'⟩
    have bornR₁ : ∀ ω, (X.fusedNode (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).m Ou IOu [(u,false)]).2.fa = some ω →
        (entranceLabel Wb (sweepName b 8 0)).map Prod.fst = [(X.vacLetter ω,true)] := by
      intro ω h
      rw [entranceLabel_words]
      simp only [hWb, chordBornTwo, hWw, List.nil_append, ownerGatherD, hfw, ownerBorn, h]
      simp [List.lookup]
    have bornL₁ : ∀ ω, (X.fusedNode (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).m Ou IOu [(u,false)]).2.fa = some ω →
        Bl (sweepName b 8 0) = unglueLeaf (X.fuseWrite (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).m Ou IOu [(u,false)])
          ((X.fuseF (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).m Ou IOu [(u,false)]).letter (X.vacLetter ω) true) := by
      intro ω h
      simp only [hBl, chordBornTwoLeaf, hLw, List.nil_append, ownerGatherD, hfw, ownerBornLeaf, h]
      simp [List.lookup]
    have run₂ := X.leafRun_ownerGatherD G₁ bg Hu₁ hlast₀ hfU bornR₁ Bl bornL₁ (fun _ => unbornL _)
    rw [hgw''] at run₁
    rw [hgw', hrestU']
    exact run₁.trans run₂
  | some ωw =>
    have hgw2 : (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).2 = 8 + 2 := by
      simp only [ownerGatherD, hfw]
    have n108 : (sweepName b 10 0 == sweepName b 8 0) = false := ne (Or.inl (by omega))
    have n108' : (sweepName b (8 + 2) 0 == sweepName b 8 0) = false := ne (Or.inl (by omega))
    have h8 : Wb (sweepName b 8 0) = [(X.vacLetter ωw,true)] := by
      simp only [hWb, chordBornTwo, ownerBorn, hfw, List.singleton_append, List.cons_append, List.lookup,
        beq_self_eq_true, Option.getD_some]
    have run₁ := X.leafRun_ownerGatherD G₀ bg Hw hlast₀ hfW (fun ω h => by
        rw [hfw] at h
        cases h
        rw [entranceLabel_words, h8]) Bl (fun ω h => by
        rw [hfw] at h
        cases h
        simp only [hBl, chordBornTwoLeaf, ownerBornLeaf, hfw, List.singleton_append, List.cons_append,
          List.lookup, beq_self_eq_true, Option.getD_some]) (fun _ => unbornL _)
    obtain ⟨G₃, -, -, -, -, -⟩ := chordGather_two_exit S wf₀ slots₀ bg C Hw hfw Wb lowW h8 (unbornW _)
    obtain ⟨W₃, Hu₃, rfU⟩ := chordGather_two_exitDisk S wf₀ slots₀ bg C Hw Hu₁ hfw
    have stemQ₀ : D.stem (M.bigonQ d) = [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
    have stemQ₃ : (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1.stem (M.bigonQ d) =
        [(w,e₃,sweepName b (8 + 1) 0,false)] ++
          [(sweepName b 8 0,sweepName b (8 + 1) 1,legName (M.name (M.bigonQ d)),false)] := by
      simp only [ownerGatherD, hfw]
      show Function.update D.stem (M.bigonQ d) _ (M.bigonQ d) = _
      rw [Function.update_self, stemQ₀]
      rfl
    have rowU₃ := Hu₃.row W₃
    rw [hgw2] at run₁
    rw [hgw, hrestU, hgw2]
    refine run₁.trans (X.leafRun_ownerGatherD G₃ bg Hu₃ (stem_eq_lastLink stemQ₃) (fun p hp => ?_)
      (fun ω h => ?_) Bl (fun ω h => ?_) (fun _ => unbornL _))
    · rw [rowU₃, List.mem_singleton] at hp
      subst hp
      rw [rfU]
      exact ⟨fu, fu'⟩
    · rw [entranceLabel_words]
      simp only [hWb, chordBornTwo, ownerBorn, hfw, hgw2, h, List.singleton_append, List.cons_append,
        List.nil_append, List.lookup, n108, n108', beq_self_eq_true, Option.getD_some]
    · simp only [hBl, chordBornTwoLeaf, ownerBornLeaf, hfw, hgw2, h, List.singleton_append, List.cons_append,
        List.nil_append, List.lookup, n108, n108', beq_self_eq_true, Option.getD_some]

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
