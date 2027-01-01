module

public import SymPlGH.Even.Direct.GatherBigonFar
public import SymPlGH.Even.Direct.Seed.SeedReplays
public import SymPlGH.Even.Direct.NamesLinkedDecide

/-!
# The gather of the interior of a chord as a function of the data, and the gather on one disk

Theorem 14.10 and Lemma 14.23. The gather of a fused
disk is a function of the data (`ReplayTable.FoldedExtraction.ownerGatherD`): the fusion of the disk on its boundary,
then, when the owner has a vacuum of the bank `false`, its ungluing onto the born wire of the step and the exit of the
vacuum through the last strip of the stem of `Q`, read off that stem. The gather of the interior of a chord before the
bundling (`chordGatherPre`) is the gather of one disk on both inner sides when `w` is joined to `u` through the
interior, otherwise the gather of the disk on `w` and then of the disk on `u`, the part joined to `u`; it gives the
data, the step of the bundling and the gathered owners (`ownerAfter`); its born wires, one for every vacuum that
leaves, carry the current of their vacuum (`chordBorn`), with distinct names of the sweep (`chordBorn_names`,
`chordBorn_nodup`), and its events continue every born wire through the strip of the exit onto the second wire of the
exit (`chordEvents`). `GatherDone` collects what the bundling needs: the facts of the gather, whose words are those of
the born wires, the gathered interior and its naturality for the passage of `A_L`, and no wire born at the step of the
bundling. The inner sides of a chord lie on the face of the mate of `Q` (`chordSides_face`); when they are
linked through the interior, the gather of the one disk gives these facts (`chordGather_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The inner sides of a chord lie on the face of the mate of `Q`** (Section 14). -/
theorem chordSides_face {M : LiveMap} {D : ClearData} (hW : D.Written T M) (hF : D.Faces T M) {d : ℕ}
    (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold) :
    (M.SameFace (M.pair (M.bigonQ d)) (D.rf u) ∧ M.SameFace (D.rf u) (M.pair (M.bigonQ d))) ∧
      (M.SameFace (M.pair (M.bigonQ d)) (D.rf w) ∧ M.SameFace (D.rf w) (M.pair (M.bigonQ d))) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have F : StemFaces T M D.m D.old D.stem D.fringe D.rf := hF
  have col := W.coloured
  obtain ⟨⟨pB, qB, -, -⟩, -, -, -⟩ := bg.byShore col W.shored
  obtain ⟨-, -, -, sP, -⟩ := F.stems (M.bigonP d) pB (e₁,u,legName (M.name (M.bigonP d)),true) (by rw [C.stemP]; simp)
  obtain ⟨-, -, -, sQ, -⟩ := F.stems (M.bigonQ d) qB (w,e₃,legName (M.name (M.bigonQ d)),false)
    (by rw [C.stemQ]; simp)
  simp only [↓reduceIte, Bool.false_eq_true] at sP sQ
  have qLt := (col.pair_white qB).1
  have hu := (bg.pair_sameFace col).1.trans sP
  exact ⟨⟨hu, hu.symm col qLt⟩, ⟨sQ, sQ.symm col qLt⟩⟩

/-- The names of a sweep are equal exactly at the same step and slot. -/
theorem sweepName_inj {b k j k' j' : ℕ} : sweepName b k j = sweepName b k' j' ↔ k = k' ∧ j = j' :=
  ⟨sweepName_injective b, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩

/-- The inner side of the last link of a stem. -/
def lastLinkY₁ (L : List StripLink) : ℕ := (L.getLast?.map fun l => l.1).getD 0

/-- The outer side of the last link of a stem. -/
def lastLinkY₂ (L : List StripLink) : ℕ := (L.getLast?.map fun l => l.2.1).getD 0

/-- **The words of the wire born at a step**: the word `a` on the slot `0` of the step `k`, the words `W` elsewhere. -/
def bornWords (b k : ℕ) (a : Word) (W : ℕ → Word) : ℕ → Word :=
  fun e => if e = sweepName b k 0 then a else W e

/-- The born words at the born name are the born word. -/
theorem bornWords_born (b k : ℕ) (a : Word) (W : ℕ → Word) : bornWords b k a W (sweepName b k 0) = a := by
  simp [bornWords]

/-- The letters of the entrance label at the born name are the born word. -/
theorem bornWords_label (b k : ℕ) (a : Word) (W : ℕ → Word) :
    (entranceLabel (bornWords b k a W) (sweepName b k 0)).map Prod.fst = a := by
  rw [entranceLabel_words]
  simp [bornWords]

/-- The born words at a sweep name of another step are the old words. -/
theorem bornWords_off {b k k' : ℕ} (j : ℕ) (a : Word) (W : ℕ → Word) (h₀ : k' ≠ k) :
    bornWords b k a W (sweepName b k' j) = W (sweepName b k' j) := by
  have n₀ : sweepName b k' j ≠ sweepName b k 0 := fun e => h₀ (sweepName_injective b e).1
  simp only [bornWords, n₀, ↓reduceIte]

/-- The entrance label of a ribbon with the empty word is empty. -/
theorem entranceLabel_of_nil {W : ℕ → Word} {e : ℕ} (h : W e = []) : entranceLabel W e = [] := by
  simp [entranceLabel, h]

/-- **The word of a wire born at a step**, read off the list of the born wires. -/
theorem lookup_born (b k : ℕ) (a : Word) (B : List (ℕ × Word)) (e : ℕ) :
    (((sweepName b k 0, a) :: B).lookup e).getD [] = bornWords b k a (fun e => (B.lookup e).getD []) e := by
  unfold bornWords
  by_cases h₀ : e = sweepName b k 0
  · subst h₀
    simp
  · have b₀ : (e == sweepName b k 0) = false := beq_false_of_ne h₀
    simp only [List.lookup_cons, b₀, h₀, ↓reduceIte]

namespace ReplayTable.FoldedExtraction

variable {X : T.FoldedExtraction}

variable (X) in
/-- **The owner of a fused disk after its gather** (Section 14): the fused owner, with its vacuum of the bank
`false`, when it has one, unglued onto the born wire of the step `kk`. -/
def ownerAfter (D : ClearData) (b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    MacroVertex :=
  match (X.fusedNode D.m O IO Bd).2.fa with
  | none => X.fusedOwner D.m O IO Bd
  | some ω => (.inr (unglueLast (X.currentCup ω) (X.fuseF D.m O IO Bd).e₀ ((X.fuseD D O rest IO Bd).m.1.length + 1)
      (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb)
      (X.fusedNode D.m O IO Bd).2.map ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true)
      (X.fuseD D O rest IO Bd).m.1.length), (X.fusedOwner D.m O IO Bd).2 ++ [(sweepName b kk 0, true)])

variable (X) in
/-- The old nodes beside the next disk after the gather of a fused disk `O` fused beside `restF`: the others `rest`,
the owner and, when its vacuum leaves, the vacuum on its new wire. -/
def ownerRest (D : ClearData) (b kk : ℕ) (O restF rest : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    List MacroVertex :=
  match (X.fusedNode D.m O IO Bd).2.fa with
  | none => rest ++ [X.fusedOwner D.m O IO Bd]
  | some ω => (rest ++ [X.ownerAfter D b kk O restF IO Bd]) ++ [(.inl ω, [(sweepName b (kk + 1) 1, false)])]

variable (X) in
/-- **The gather of a fused disk** (Section 14): the fusion of the disk `O` on its boundary `Bd`;
when the owner has a vacuum of the bank `false`, its ungluing onto the born wire of the step `kk` on the face of the
mate of `Q` and the exit of the vacuum through the last strip of the stem of `Q`; with the next step. -/
def ownerGatherD (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : ClearData × ℕ :=
  match (X.fusedNode D.m O IO Bd).2.fa with
  | none => (X.fuseD D O rest IO Bd, kk)
  | some ω =>
    (T.exitD M (unglueD (X.fuseD D O rest IO Bd) (X.fusedOwner D.m O IO Bd) rest
        (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb) (X.fusedNode D.m O IO Bd).2.map
        (X.currentCup ω) ω (X.fuseF D.m O IO Bd).e₀ ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true)
        (sweepName b kk 0) (M.pair (M.bigonQ d)))
      (M.bigonQ d) (D.stem (M.bigonQ d)).dropLast (lastLinkY₁ (D.stem (M.bigonQ d)))
      (lastLinkY₂ (D.stem (M.bigonQ d))) ω (sweepName b kk 0) (sweepName b (kk + 1) 0) (sweepName b (kk + 1) 1),
      kk + 2)

variable (X) in
/-- **The gather of an interior on two disks before the bundling** (Section 14): the gather of
the disk `Ow` on `w` beside `Ou` and the others `rest`, at the step `8`, then of the disk `Ou` on `u`; the data, the
step of the bundling and the two owners. -/
def chordGatherTwo (M : LiveMap) (D : ClearData) (d b u w : ℕ) (Ou Ow rest : List MacroVertex) (IOu IOw : List ℕ) :
    ClearData × ℕ × List MacroVertex :=
  let gw := X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]
  let restU := X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w, true)]
  let gu := X.ownerGatherD M gw.1 d b gw.2 Ou restU IOu [(u, false)]
  (gu.1, gu.2, [X.ownerAfter D b 8 Ow (Ou ++ rest) IOw [(w, true)], X.ownerAfter gw.1 b gw.2 Ou restU IOu [(u, false)]])

variable (X) in
/-- **The gather of the interior of a chord before the bundling** (Section 14): when `w` is
joined to `u` through the interior `O`, the gather of one disk on both, at the step `8`; otherwise the gather of the
disk on `w`, then of the disk on `u`, the part joined to `u`; the data, the step of the bundling and the owners. -/
def chordGatherPre (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    ClearData × ℕ × List MacroVertex :=
  if NamesLinked O u w then
    ((X.ownerGatherD M D d b 8 O rest IO [(u, false), (w, true)]).1,
      (X.ownerGatherD M D d b 8 O rest IO [(u, false), (w, true)]).2,
      [X.ownerAfter D b 8 O rest IO [(u, false), (w, true)]])
  else X.chordGatherTwo M D d b u w (linkedPart O u) (unlinkedPart O u) rest (linkedNames IO O u)
    (unlinkedNames IO O u)

variable (X) in
/-- **The born wire of the gather of one owner, with its word** (Section 14): when the second factor of the fused node
is a vacuum, the wire it is unglued onto, carrying the flagged current of the vacuum; none otherwise. -/
def ownerBorn (D : ClearData) (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    List (ℕ × Word) :=
  match (X.fusedNode D.m O IO Bd).2.fa with
  | none => []
  | some ω => [(sweepName b kk 0, [(X.vacLetter ω, true)])]

variable (X) in
/-- **The events of the gather of one owner** (Section 14): when the second factor of the fused node is a
vacuum, the continuation of the wire it is unglued onto, one letter, through the strip of the exit onto the second
wire of the exit; none otherwise. -/
def ownerEvents (D : ClearData) (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    List WiringEvent :=
  match (X.fusedNode D.m O IO Bd).2.fa with
  | none => []
  | some _ => exitEvents (sweepName b kk 0) 1 (sweepName b (kk + 1) 1)

variable (X) in
/-- **The born wires of the gather of an interior on two disks** (Section 14), by the steps of `chordGatherTwo`: those
of the owner on `w` at the step `8`, then those of the owner on `u` at the step after it. -/
def chordBornTwo (M : LiveMap) (D : ClearData) (d b u w : ℕ) (Ou Ow rest : List MacroVertex) (IOu IOw : List ℕ) :
    List (ℕ × Word) :=
  X.ownerBorn D b 8 Ow IOw [(w, true)] ++
    X.ownerBorn (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).1 b
      (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).2 Ou IOu [(u, false)]

variable (X) in
/-- **The born wires of the gather of the interior of a chord** (Section 14), by the cases of `chordGatherPre`: those of
the one owner, or those of the two owners. -/
def chordBorn (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    List (ℕ × Word) :=
  if NamesLinked O u w then X.ownerBorn D b 8 O IO [(u, false), (w, true)]
  else X.chordBornTwo M D d b u w (linkedPart O u) (unlinkedPart O u) rest (linkedNames IO O u)
    (unlinkedNames IO O u)

variable (X) in
/-- **The events of the gather of an interior on two disks** (Section 14), by the steps of
`chordGatherTwo`: those of the
owner on `w` at the step `8`, then those of the owner on `u` at the step after it. -/
def chordEventsTwo (M : LiveMap) (D : ClearData) (d b u w : ℕ) (Ou Ow rest : List MacroVertex) (IOu IOw : List ℕ) :
    List WiringEvent :=
  X.ownerEvents D b 8 Ow IOw [(w, true)] ++
    X.ownerEvents (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).1 b
      (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).2 Ou IOu [(u, false)]

variable (X) in
/-- **The events of the gather of the interior of a chord** (Section 14), by the cases of
`chordGatherPre`: those of the one
owner, or those of the two owners. -/
def chordEvents (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    List WiringEvent :=
  if NamesLinked O u w then X.ownerEvents D b 8 O IO [(u, false), (w, true)]
  else X.chordEventsTwo M D d b u w (linkedPart O u) (unlinkedPart O u) rest (linkedNames IO O u)
    (unlinkedNames IO O u)

variable (X) in
/-- **The scale of the gather of an interior on two disks** (Section 14), by the steps of `chordGatherTwo`:
the scale of the fusion of the disk on `w`, times that of the fusion of the disk on `u` on the data after the gather of
the first. -/
def chordGatherScaleTwo (M : LiveMap) (D : ClearData) (d b u w : ℕ) (Ou Ow rest : List MacroVertex)
    (IOu IOw : List ℕ) : K :=
  (X.fusedNode D.m Ow IOw [(w, true)]).2.scale *
    (X.fusedNode (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).1.m Ou IOu [(u, false)]).2.scale

variable (X) in
/-- **The scale of the gather of the interior of a chord** (for Lemma 14.13): the scale of the fusion of its one
disk on `u` and `w`, or the product of the scales of the fusions of its disk on `w` and, on the data after its gather,
of its disk on `u`. -/
def chordGatherScale (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) : K :=
  if NamesLinked O u w then (X.fusedNode D.m O IO [(u, false), (w, true)]).2.scale
  else (X.fusedNode D.m (unlinkedPart O u) (unlinkedNames IO O u) [(w, true)]).2.scale *
    (X.fusedNode (X.ownerGatherD M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u)
      [(w, true)]).1.m (linkedPart O u) (linkedNames IO O u) [(u, false)]).2.scale

variable (X) in
/-- The gather of a fused disk moves on two steps when its vacuum leaves, otherwise none. -/
theorem ownerGatherD_snd (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) :
    (X.ownerGatherD M D d b kk O rest IO Bd).2 = kk ∨ (X.ownerGatherD M D d b kk O rest IO Bd).2 = kk + 2 := by
  cases hfa : (X.fusedNode D.m O IO Bd).2.fa with
  | none => exact Or.inl (by simp only [ownerGatherD, hfa])
  | some ω => exact Or.inr (by simp only [ownerGatherD, hfa])

variable (X) in
/-- The born wires of a fused disk: none, or the slot `0` of the step, with one word of one letter. -/
theorem ownerBorn_cases (D : ClearData) (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    X.ownerBorn D b kk O IO Bd = [] ∨ ∃ a, X.ownerBorn D b kk O IO Bd = [(sweepName b kk 0, [a])] := by
  cases hfa : (X.fusedNode D.m O IO Bd).2.fa with
  | none => exact Or.inl (by simp only [ownerBorn, hfa])
  | some ω => exact Or.inr ⟨(X.vacLetter ω, true), by simp only [ownerBorn, hfa]⟩

variable (X) in
/-- The born wires of a fused disk: at most one, carrying a word of one letter. -/
theorem ownerBorn_size (D : ClearData) (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    (X.ownerBorn D b kk O IO Bd).length ≤ 1 ∧ ∀ p ∈ X.ownerBorn D b kk O IO Bd, p.2.length = 1 := by
  rcases X.ownerBorn_cases D b kk O IO Bd with h | ⟨a, h⟩ <;> rw [h]
  · exact ⟨Nat.zero_le 1, fun p hp => absurd hp List.not_mem_nil⟩
  · refine ⟨le_rfl, fun p hp => ?_⟩
    rw [List.mem_singleton.mp hp]
    rfl

variable (X) in
/-- The born wires of a fused disk are named by the slot `0` of the step. -/
theorem ownerBorn_names (D : ClearData) (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    ∀ p ∈ X.ownerBorn D b kk O IO Bd, p.1 = sweepName b kk 0 := by
  intro p hp
  rcases X.ownerBorn_cases D b kk O IO Bd with h | ⟨a, h⟩ <;> rw [h] at hp
  · exact absurd hp List.not_mem_nil
  · rw [List.mem_singleton.mp hp]

variable (X) in
/-- The events of the gather of one owner: none, or the continuation of the slot `0` of the step onto the slot `1` of
the next. -/
theorem ownerEvents_cases (D : ClearData) (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    X.ownerEvents D b kk O IO Bd = [] ∨
      X.ownerEvents D b kk O IO Bd = exitEvents (sweepName b kk 0) 1 (sweepName b (kk + 1) 1) := by
  cases hfa : (X.fusedNode D.m O IO Bd).2.fa with
  | none => exact Or.inl (by simp only [ownerEvents, hfa])
  | some ω => exact Or.inr (by simp only [ownerEvents, hfa])

variable (X) in
/-- The intervals of the events of the gather of one owner are the slot `0` of the step and the slot `1` of the
next. -/
theorem ownerEvents_names (D : ClearData) (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    ∀ ev ∈ X.ownerEvents D b kk O IO Bd, ∀ iv ∈ ev.2, iv.1 = sweepName b kk 0 ∨ iv.1 = sweepName b (kk + 1) 1 := by
  intro ev hev iv hiv
  rcases X.ownerEvents_cases D b kk O IO Bd with h | h <;> rw [h] at hev
  · exact absurd hev List.not_mem_nil
  · simp only [exitEvents, contEvents, List.map_cons, List.map_nil, List.mem_singleton] at hev
    subst hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

variable (X) in
/-- **The born wires of the gather of an interior are named by its sweep**, at the steps `8` to `11`, on the slots `0`
and `1`. -/
theorem chordBorn_names (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    ∀ p ∈ X.chordBorn M D d b u w O rest IO, ∃ k ≤ 11, ∃ j ≤ 1, p.1 = sweepName b k j := by
  intro p hp
  unfold chordBorn chordBornTwo at hp
  split_ifs at hp
  · exact ⟨8, by omega, 0, Nat.zero_le 1, X.ownerBorn_names D b 8 O IO _ p hp⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact ⟨8, by omega, 0, Nat.zero_le 1, X.ownerBorn_names D b 8 _ _ _ p hp⟩
    · have := X.ownerGatherD_snd M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u)
        [(w, true)]
      exact ⟨_, by omega, 0, Nat.zero_le 1, X.ownerBorn_names _ b _ _ _ _ p hp⟩

variable (X) in
/-- **The intervals of the events of the gather of an interior are named by its sweep**, at the steps `8` to `11`, on
the slots `0` and `1`. -/
theorem chordEvents_names (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    ∀ ev ∈ X.chordEvents M D d b u w O rest IO, ∀ iv ∈ ev.2, ∃ k ≤ 11, ∃ j ≤ 1, iv.1 = sweepName b k j := by
  intro ev hev iv hiv
  unfold chordEvents chordEventsTwo at hev
  have own : ∀ kk ≤ 10, ∀ D' O' IO' Bd', ev ∈ X.ownerEvents D' b kk O' IO' Bd' →
      ∃ k ≤ 11, ∃ j ≤ 1, iv.1 = sweepName b k j := fun kk hk D' O' IO' Bd' h => by
    rcases X.ownerEvents_names D' b kk O' IO' Bd' ev h iv hiv with e | e
    · exact ⟨kk, by omega, 0, Nat.zero_le 1, e⟩
    · exact ⟨kk + 1, by omega, 1, le_rfl, e⟩
  split_ifs at hev
  · exact own 8 (by omega) _ _ _ _ hev
  · have := X.ownerGatherD_snd M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u)
      [(w, true)]
    rcases List.mem_append.mp hev with h | h
    · exact own 8 (by omega) _ _ _ _ h
    · exact own _ (by omega) _ _ _ _ h

variable (X) in
/-- **The events of the gather of an interior are at most two continuations**, of three entries each. -/
theorem chordEvents_length (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    (X.chordEvents M D d b u w O rest IO).length ≤ 2 ∧
      ∀ ev ∈ X.chordEvents M D d b u w O rest IO, ev.2.length = 2 := by
  have own : ∀ D' kk O' IO' Bd', (X.ownerEvents D' b kk O' IO' Bd').length ≤ 1 ∧
      ∀ ev ∈ X.ownerEvents D' b kk O' IO' Bd', ev.2.length = 2 := fun D' kk O' IO' Bd' => by
    rcases X.ownerEvents_cases D' b kk O' IO' Bd' with h | h <;> rw [h]
    · exact ⟨Nat.zero_le 1, fun ev hev => absurd hev List.not_mem_nil⟩
    · refine ⟨le_rfl, fun ev hev => ?_⟩
      simp only [exitEvents, contEvents, List.map_cons, List.map_nil, List.mem_singleton] at hev
      rw [hev]
      rfl
  unfold chordEvents chordEventsTwo
  split_ifs
  · obtain ⟨l, two⟩ := own D 8 O IO [(u, false), (w, true)]
    exact ⟨by omega, two⟩
  · obtain ⟨l₁, two₁⟩ := own D 8 (unlinkedPart O u) (unlinkedNames IO O u) [(w, true)]
    obtain ⟨l₂, two₂⟩ := own (X.ownerGatherD M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest)
      (unlinkedNames IO O u) [(w, true)]).1 (X.ownerGatherD M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest)
      (unlinkedNames IO O u) [(w, true)]).2 (linkedPart O u) (linkedNames IO O u) [(u, false)]
    refine ⟨by rw [List.length_append]; omega, fun ev hev => ?_⟩
    rcases List.mem_append.mp hev with h | h
    · exact two₁ ev h
    · exact two₂ ev h

variable (X) in
/-- **The gather of an interior bears at most two wires, each carrying a word of one letter** (for Lemma 14.13): one for
every vacuum that leaves. -/
theorem chordBorn_size (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    (X.chordBorn M D d b u w O rest IO).length ≤ 2 ∧ ∀ p ∈ X.chordBorn M D d b u w O rest IO, p.2.length = 1 := by
  unfold chordBorn chordBornTwo
  split_ifs
  · obtain ⟨l, one⟩ := X.ownerBorn_size D b 8 O IO [(u, false), (w, true)]
    exact ⟨by omega, one⟩
  · obtain ⟨l₁, one₁⟩ := X.ownerBorn_size D b 8 (unlinkedPart O u) (unlinkedNames IO O u) [(w, true)]
    obtain ⟨l₂, one₂⟩ := X.ownerBorn_size (X.ownerGatherD M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest)
      (unlinkedNames IO O u) [(w, true)]).1 b (X.ownerGatherD M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest)
      (unlinkedNames IO O u) [(w, true)]).2 (linkedPart O u) (linkedNames IO O u) [(u, false)]
    refine ⟨by rw [List.length_append]; omega, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact one₁ p hp
    · exact one₂ p hp

variable (X) in
/-- The born wires of the gather of an interior on two disks have distinct names. -/
theorem chordBornTwo_nodup (M : LiveMap) (D : ClearData) (d b u w : ℕ) (Ou Ow rest : List MacroVertex)
    (IOu IOw : List ℕ) : ((X.chordBornTwo M D d b u w Ou Ow rest IOu IOw).map Prod.fst).Nodup := by
  unfold chordBornTwo
  cases hfw : (X.fusedNode D.m Ow IOw [(w, true)]).2.fa with
  | none =>
    have h₁ : X.ownerBorn D b 8 Ow IOw [(w, true)] = [] := by simp only [ownerBorn, hfw]
    have h₂ : (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).2 = 8 := by
      simp only [ownerGatherD, hfw]
    rw [h₁, h₂, List.nil_append]
    rcases X.ownerBorn_cases (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).1 b 8 Ou IOu [(u, false)]
      with h | ⟨a, h⟩ <;> rw [h] <;> simp [sweepName_inj]
  | some ω =>
    have h₁ : X.ownerBorn D b 8 Ow IOw [(w, true)] = [(sweepName b 8 0, [(X.vacLetter ω, true)])] := by
      simp only [ownerBorn, hfw]
    have h₂ : (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).2 = 8 + 2 := by
      simp only [ownerGatherD, hfw]
    rw [h₁, h₂]
    rcases X.ownerBorn_cases (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).1 b (8 + 2) Ou IOu
      [(u, false)] with h | ⟨a, h⟩ <;> rw [h] <;> simp [sweepName_inj]

variable (X) in
/-- **The born wires of the gather of an interior have distinct names.** -/
theorem chordBorn_nodup (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    ((X.chordBorn M D d b u w O rest IO).map Prod.fst).Nodup := by
  unfold chordBorn
  split_ifs
  · rcases X.ownerBorn_cases D b 8 O IO [(u, false), (w, true)] with h | ⟨a, h⟩ <;> rw [h] <;> simp [sweepName_inj]
  · exact X.chordBornTwo_nodup M D d b u w _ _ rest _ _

/-- The facts of the gather hold at a scale equal to their scale. -/
theorem GatherFacts.congr_scale {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ}
    {B : ℕ → LabelledWord} {E : List WiringEvent} {sc sc' : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc)
    (h : sc = sc') : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc' :=
  h ▸ G

variable (X) in
/-- **The gather of a white bigon before the bundling** (Section 14): the facts of the gather from
`D₀` up to the data `P.1` at the step `P.2.1` at the scale `sc`, its born wires `B` carrying their words; the gathered
interior `P.2.2` before the bundling of the stem of `Q`, natural for the passage of `A_L`; and no wire born at the step
of the bundling. -/
def GatherDone (ws : WordProgram) (M : LiveMap) (D₀ : ClearData) (b e₀ : ℕ) (E : List WiringEvent) (d e₁ u : ℕ)
    (B : List (ℕ × Word)) (P : ClearData × ℕ × List MacroVertex) (sc : K) : Prop :=
  X.GatherFacts ws M D₀ P.1 b 0 P.2.1 e₀ (entranceLabel fun e => (B.lookup e).getD []) E sc ∧
    GatherAt M P.1 d e₁ u P.2.2 ∧
    (∀ v ∈ P.2.2, IsNaturalState T.alphabet.dim T.q (T.pass false) (v.2.flatMap (portWord (macroWord P.1.m)))
      (nodeState T.alphabet P.1.m.1 (macroWord P.1.m) v)) ∧
    ∀ j, (B.lookup (sweepName b P.2.1 j)).getD [] = []

/-- **The gather is done with the born wires `B`** at the scale of its facts, when they carry words `Wb` that are
those of `B`. -/
theorem GatherDone.of_words {ws : WordProgram} {M : LiveMap} {D₀ : ClearData} {b e₀ : ℕ} {E : List WiringEvent}
    {d e₁ u : ℕ} {B : List (ℕ × Word)} {P : ClearData × ℕ × List MacroVertex} {Wb : ℕ → Word}
    (hW : ∀ e, (B.lookup e).getD [] = Wb e) {sc : K}
    (G : X.GatherFacts ws M D₀ P.1 b 0 P.2.1 e₀ (entranceLabel Wb) E sc) (GA : GatherAt M P.1 d e₁ u P.2.2)
    (nat : ∀ v ∈ P.2.2, IsNaturalState T.alphabet.dim T.q (T.pass false) (v.2.flatMap (portWord (macroWord P.1.m)))
      (nodeState T.alphabet P.1.m.1 (macroWord P.1.m) v)) (off : ∀ j, Wb (sweepName b P.2.1 j) = []) :
    X.GatherDone ws M D₀ b e₀ E d e₁ u B P sc := by
  have hf : (fun e => (B.lookup e).getD []) = Wb := funext hW
  refine ⟨?_, GA, nat, fun j => by rw [hW]; exact off j⟩
  rw [hf]
  exact G

/-- **The gather of the interior of a chord on one disk** (Section 14): from the data
after the clearing, whose interior is one disk with `u` and `w` linked through it beside the other old nodes `rest`, the
gather before the bundling (the fusion, the exit of the vacuum of the bank `false` of the owner when it has one) gives
the facts the bundling needs, with the events of the clearing and of the gather. -/
theorem chordGather_one {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ} {Ec : List WiringEvent}
    (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed) (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ}
    (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (link : NamesLinked Oold u w) (disk : DiskOn Oold [u, w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) :
    X.GatherDone ws M D₀ b e₀ (Ec ++ X.chordEvents M D d b u w Oold rest IO) d e₁ u
      (X.chordBorn M D d b u w Oold rest IO) (X.chordGatherPre M D d b u w Oold rest IO)
      (X.chordGatherScale M D d b u w Oold rest IO) := by
  have hS : X.chordGatherScale M D d b u w Oold rest IO = 1 * (X.fusedNode D.m Oold IO [(u,false),(w,true)]).2.scale :=
    by rw [one_mul]; simp only [chordGatherScale, link, ↓reduceIte]
  rw [hS]
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  have col := W.coloured
  obtain ⟨⟨-, qB, -, -⟩, -, nd4, -⟩ := bg.byShore col W.shored
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd4
  obtain ⟨⟨pq, -, -⟩, ⟨qfp, qfq⟩, -⟩ := nd4
  obtain ⟨⟨fu, fu'⟩, ⟨fw, fw'⟩⟩ := chordSides_face S.written S.faces bg C
  have H := X.chordFuse_one S.written S.faces bg C kinds recNodes opp based oldP link disk hold
  have row := H.row S.written
  set Bd : List (ℕ × Bool) := [(u,false),(w,true)] with hBd
  set D₁ := X.fuseD D Oold rest IO Bd with hD₁
  set O₁ := X.fusedOwner D.m Oold IO Bd with hO₁
  have empty₀ : ∀ k j, k < 8 → entranceLabel (fun _ => ([] : Word)) (sweepName b k j) = [] := fun _ _ _ => by
    simp [entranceLabel]
  have GA₁ : GatherAt M D₁ d e₁ u [O₁] := by
    refine ⟨C.stemP, C.bareP, C.bareQ, C.fringeP, C.fringeQ, by show D.stem _ ≠ []; rw [C.stemQ]; simp,
      fun l hl => by
        change l ∈ D.stem (M.bigonQ d) at hl
        rw [C.stemQ, List.mem_singleton] at hl
        rw [hl], List.singleton_subperm_iff.mpr (List.mem_append_right _ (List.mem_singleton_self _)), ?_,
      fun v hv => by rw [List.mem_singleton.mp hv, row]; simp⟩
    show ([O₁].flatMap Prod.snd).Perm ((u,false) :: (D.stem (M.bigonQ d)).map fun l => (l.1,true))
    rw [C.stemQ]
    simp [row, hBd]
  cases hfa : (X.fusedNode D.m Oold IO Bd).2.fa with
  | none =>
    -- the owner is natural: the bundling reads the bigon as one chord
    have G₁ := (GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word)) empty₀).fuseDisk H
    have nat₁ : ∀ v ∈ [O₁], IsNaturalState T.alphabet.dim T.q (T.pass false) (v.2.flatMap (portWord (macroWord D₁.m)))
        (nodeState T.alphabet D₁.m.1 (macroWord D₁.m) v) := by
      intro v hv
      rw [List.mem_singleton.mp hv]
      exact H.noneNatural S.written hfa
    have hfa' : (X.fusedNode D.m Oold IO [(u,false),(w,true)]).2.fa = none := hfa
    have hP : X.chordGatherPre M D d b u w Oold rest IO = (D₁, 8, [O₁]) := by
      simp only [chordGatherPre, link, ↓reduceIte, ownerGatherD, ownerAfter, hfa']
      try rfl
    have hB : X.chordBorn M D d b u w Oold rest IO = [] := by
      simp only [chordBorn, link, ↓reduceIte, ownerBorn, hfa']
    have hE : X.chordEvents M D d b u w Oold rest IO = [] := by
      simp only [chordEvents, link, ↓reduceIte, ownerEvents, hfa']
    rw [hP, hB, hE, List.append_nil]
    exact GatherDone.of_words (fun _ => rfl) G₁ GA₁ nat₁ (fun _ => rfl)
  | some ω =>
    -- the vacuum of the owner leaves through the stem of `Q`, then the stem is bundled
    obtain ⟨hv, hx, hb, hsrc, htgt, yWord, hω, typedJ, hvb, natJ⟩ := H.lastFactor S.written hfa
    set Wb : ℕ → Word := bornWords b 8 [(X.vacLetter ω,true)] (fun _ => []) with hWb
    have off : ∀ k j, k ≠ 8 → Wb (sweepName b k j) = [] := fun k j h8 => by rw [hWb, bornWords_off j _ _ h8]
    have born₀ : ∀ k j, k < 8 → entranceLabel Wb (sweepName b k j) = [] := fun k j hk =>
      entranceLabel_of_nil (off k j (by omega))
    have bornR : (entranceLabel Wb (sweepName b 8 0)).map Prod.fst = [(X.vacLetter ω,true)] :=
      bornWords_label b 8 _ _
    have unbornR'' : entranceLabel Wb (sweepName b (8 + 1) 1) = [] := entranceLabel_of_nil (off 9 1 (by omega))
    have G₁ := (GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel Wb) born₀).fuseDisk H
    have gv := H.fusedGather S.written
    have hold₁ : D₁.old.Perm (O₁ :: rest) := List.perm_append_comm
    have hf : ∀ p ∈ O₁.2, M.SameFace (M.pair (M.bigonQ d)) (D₁.rf p.1) ∧
        M.SameFace (D₁.rf p.1) (M.pair (M.bigonQ d)) := by
      rw [row]
      intro p hp
      simp only [hBd, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨fu, fu'⟩
      · exact ⟨fw, fw'⟩
    have hstem₁ : D₁.stem (M.bigonQ d) = [] ++ [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
    set O₁' : MacroVertex := (.inr (unglueLast (X.currentCup ω) (X.fuseF D.m Oold IO Bd).e₀ (D₁.m.1.length + 1)
      (X.vexprE (X.fuseF D.m Oold IO Bd) (X.fusedNode D.m Oold IO Bd).2.fb)
      (X.fusedNode D.m Oold IO Bd).2.map ((X.fuseF D.m Oold IO Bd).letter (X.vacLetter ω) true) D₁.m.1.length),
      O₁.2 ++ [(sweepName b 8 0,true)]) with hO₁'
    obtain ⟨G₃, nat₃, -, -, -, -⟩ := G₁.exitOwner bg [] w e₃ hstem₁ O₁ rest hold₁ hv gv hx hb hsrc htgt yWord typedJ hvb
      natJ hf
      bornR unbornR'' (fun W₂ sl₂ => T.exitLocal_planar M _ W₂ (bg.byShore col W.shored).1.2.1 [] w e₃ hstem₁
        (owner := O₁') (by simp [unglueD]) (List.mem_append_right _ List.mem_cons_self) (by simp [hO₁']) [u]
        (by simp [hO₁', row, hBd]) _ _
        (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact sl₂.fresh 0
          · exact sl₂.fresh 1)
        (fun e => by have := (sweepName_injective b e).2; omega)) [] (by simp) (by simp)
    set D₃ := T.exitD M (unglueD D₁ O₁ rest (X.vexprE (X.fuseF D.m Oold IO Bd) (X.fusedNode D.m Oold IO Bd).2.fb)
      (X.fusedNode D.m Oold IO Bd).2.map (X.currentCup ω) ω (X.fuseF D.m Oold IO Bd).e₀
      ((X.fuseF D.m Oold IO Bd).letter (X.vacLetter ω) true) (sweepName b 8 0)
      (M.pair (M.bigonQ d))) (M.bigonQ d) [] w e₃ ω (sweepName b 8 0) (sweepName b (8 + 1) 0)
      (sweepName b (8 + 1) 1) with hD₃
    have stem₃ : ∀ k, k ≠ M.bigonQ d → D₃.stem k = D.stem k := fun k hk => by
      show Function.update D.stem (M.bigonQ d) _ k = D.stem k
      rw [Function.update_of_ne hk]
    have stemQ₃ : D₃.stem (M.bigonQ d) = [(w,e₃,sweepName b (8 + 1) 0,false),
        (sweepName b 8 0,sweepName b (8 + 1) 1,legName (M.name (M.bigonQ d)),false)] := by
      show Function.update D.stem (M.bigonQ d) _ (M.bigonQ d) = _
      rw [Function.update_self]
      rfl
    have GA₃ : GatherAt M D₃ d e₁ u [O₁'] := by
      refine ⟨by rw [stem₃ _ pq]; exact C.stemP, by rw [stem₃ _ fun h => qfq h.symm]; exact C.bareP,
        by rw [stem₃ _ fun h => qfp h.symm]; exact C.bareQ, C.fringeP, C.fringeQ, by rw [stemQ₃]; simp,
        fun l hl => by rw [stemQ₃] at hl; simp at hl; rcases hl with rfl | rfl <;> rfl, ?_, ?_,
        fun v hv => by rw [List.mem_singleton.mp hv]; simp [hO₁']⟩
      · refine List.singleton_subperm_iff.mpr (List.mem_append_left _ ((List.mem_erase_of_ne (by simp [hO₁'])).mpr ?_))
        show O₁' ∈ rest ++ [O₁', _]
        simp
      · rw [stemQ₃]
        simp [hO₁', row, hBd]
    have hfa' : (X.fusedNode D.m Oold IO [(u,false),(w,true)]).2.fa = some ω := hfa
    have hP : X.chordGatherPre M D d b u w Oold rest IO = (D₃, 8 + 2, [O₁']) := by
      simp only [chordGatherPre, link, ↓reduceIte, ownerGatherD, ownerAfter, hfa', C.stemQ, lastLinkY₁, lastLinkY₂,
        List.dropLast_singleton, List.getLast?_singleton, Option.map_some, Option.getD_some]
      try rfl
    have hB : X.chordBorn M D d b u w Oold rest IO = [(sweepName b 8 0, [(X.vacLetter ω, true)])] := by
      simp only [chordBorn, link, ↓reduceIte, ownerBorn, hfa']
    have hE : X.chordEvents M D d b u w Oold rest IO = exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1) := by
      simp only [chordEvents, link, ↓reduceIte, ownerEvents, hfa']
    have hW : ∀ e, (([(sweepName b 8 0, [(X.vacLetter ω, true)])] : List (ℕ × Word)).lookup e).getD [] = Wb e :=
      fun e => by
        rw [lookup_born]
        rfl
    rw [hP, hB, hE]
    exact GatherDone.of_words hW G₃ GA₃ (fun v hv => nat₃ v (by simpa using hv)) (fun j => off (8 + 2) j (by omega))

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
