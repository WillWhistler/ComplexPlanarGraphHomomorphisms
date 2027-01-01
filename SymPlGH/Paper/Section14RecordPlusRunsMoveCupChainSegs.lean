module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupTrace
public import SymPlGH.Paper.Section14RecordPlusRunsChain
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs

/-!
# The occurrences along a chain of placed cups

In an expression with a chain of placed cups (`PlusCatalogue.chainE`) the target after each placed cup is read port by
port: every port of the target is a **segment** (`TgtSeg`), the letters of one leaf, an identity or the cup just
placed, read forwards, or the second half of the cup just placed, read backwards. An occurrence of a node in the port
of a segment is an occurrence in its leaf (`segBlk`), and the letters of the occurrence stand at the places of the
segment where the occurrence reads them (`segLetters_blk`). Each placed cup passes every occurrence of the target
before it whole to the identity at its place, a step of a band (`chainStep_comp_pair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **A segment of the target of an expression with placed cups**: the leaf whose letters it reads, its port, `true`
when it is the second half of a cup (its letters read backwards); where it comes from: from the cup with the leaf
`ℓ` (its second half when `h`, the cup `k` of the chain) or from the target of the first expression, at the place
`pos`. -/
structure TgtSeg where
  leaf : ℕ
  port : ℕ × Bool
  rev : Bool
  org : Option (ℕ × Bool × ℕ)
  pos : ℕ
  deriving DecidableEq

section Generic

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

/-- The letters of a segment, in the order of the target. -/
def segLetters (s : TgtSeg) : List ((ℕ × ℕ) × Bool) :=
  if s.rev then (lettersAt s.leaf (portWordAt W s.port).length true).reverse
  else lettersAt s.leaf (portWordAt W s.port).length false

/-- **The occurrence of `Q` at the occurrence `kd` of the port `π` of a segment**, in its leaf `o`: in the port itself,
or, for the second half of a cup (`h`), at the occurrence of the first half that it reads backwards. -/
def segBlk (Q o : ℕ) (h : Bool) (π : ℕ × Bool) (kd : ℕ × Bool) : OccBlock :=
  if h then ⟨o, 0, (W.word π.1).length - kd.1 - (W.word Q).length, !kd.2⟩ else ⟨o, 0, kd.1, kd.2⟩

/-- The place in a port of the letter `p` of the occurrence `kd` of `Q`. -/
def segPlace (Q : ℕ) (kd : ℕ × Bool) (p : ℕ) : ℕ :=
  if kd.2 then kd.1 + (W.word Q).length - 1 - p else kd.1 + p

theorem length_segLetters (s : TgtSeg) : (segLetters W s).length = (W.word s.port.1).length := by
  unfold segLetters; split <;> simp [lettersAt, portWordAt_length]

/-- **The letters of an occurrence in a segment stand at its places.** -/
theorem segLetters_blk (Q : ℕ) (s : TgtSeg) {kd : ℕ × Bool} (hkd : kd.1 + (W.word Q).length ≤ (W.word s.port.1).length)
    {p : ℕ} (hp : p < (W.word Q).length) :
    (segLetters W s)[segPlace W Q kd p]? = some (blockLetter W Q (segBlk W Q s.leaf s.rev s.port kd) p, s.rev) := by
  have hl := portWordAt_length W s.port
  unfold segLetters segBlk segPlace blockLetter
  rcases hr : s.rev <;> rcases hk : kd.2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, hk, Bool.not_true, Bool.not_false] <;>
    simp only [lettersAt, List.getElem?_map, List.getElem?_range, List.getElem?_reverse, List.length_map,
      List.length_range, hl] <;>
    (rw [List.getElem?_eq_getElem (by simp; omega)]) <;> simp <;> omega

theorem portOccs_true_eq_seg (Q P' : ℕ) :
    portOccs W Q (P', true) = (portOccs W Q (P', false)).map fun kd =>
      ((W.word P').length - kd.1 - (W.word Q).length, !kd.2) := by
  simp [portOccs]

theorem portOccs_flip_mem_seg {Q P : ℕ} {kd : ℕ × Bool} (h : kd ∈ portOccs W Q (P, true)) :
    ((W.word P).length - kd.1 - (W.word Q).length, !kd.2) ∈ portOccs W Q (P, false) ∧
      (W.word P).length - ((W.word P).length - kd.1 - (W.word Q).length) - (W.word Q).length = kd.1 ∧
      (!!kd.2) = kd.2 := by
  rw [portOccs_true_eq_seg] at h
  obtain ⟨kd', hk', rfl⟩ := List.mem_map.mp h
  have hb := portOccs_bound W Q (P, false) kd' hk'
  rw [portWordAt_length] at hb
  simp only at hb
  refine ⟨?_, by dsimp only; omega, by simp⟩
  have e : ((W.word P).length - ((W.word P).length - kd'.1 - (W.word Q).length) - (W.word Q).length, !!kd'.2) = kd' := by
    ext <;> simp <;> omega
  rw [e]; exact hk'

theorem portOccs_flip_mem' {Q P : ℕ} {kd : ℕ × Bool} (h : kd ∈ portOccs W Q (P, false)) :
    ((W.word P).length - kd.1 - (W.word Q).length, !kd.2) ∈ portOccs W Q (P, true) := by
  rw [portOccs_true_eq_seg]; exact List.mem_map.mpr ⟨kd, h, rfl⟩

/-- An occurrence in the port of an identity. -/
theorem occAt_segBlk_id {c : CExpr S} {Q o : ℕ} {π : ℕ × Bool} (ho : (o, CExpr.identity π) ∈ leavesFrom c 0)
    {kd : ℕ × Bool} (hkd : kd ∈ portOccs W Q π) : OccAt W c Q (segBlk W Q o false π kd) :=
  ⟨_, ho, rfl, (0, π), by simp [leafPorts], rfl, by simpa [segBlk] using hkd⟩

/-- An occurrence in the port of a cup. -/
theorem occAt_segBlk_cup {c : CExpr S} {Q o : ℕ} {π : ℕ × Bool} (ho : (o, CExpr.cup π) ∈ leavesFrom c 0)
    {kd : ℕ × Bool} (hkd : kd ∈ portOccs W Q π) : OccAt W c Q (segBlk W Q o false π kd) :=
  ⟨_, ho, rfl, (0, π), by simp [leafPorts], rfl, by simpa [segBlk] using hkd⟩

/-- An occurrence in the second half of a cup is an occurrence in the cup. -/
theorem occAt_segBlk_cupB {c : CExpr S} {Q o P : ℕ} (ho : (o, CExpr.cup (P, false)) ∈ leavesFrom c 0)
    {kd : ℕ × Bool} (hkd : kd ∈ portOccs W Q (P, true)) : OccAt W c Q (segBlk W Q o true (P, true) kd) :=
  ⟨_, ho, rfl, (0, (P, false)), by simp [leafPorts], rfl, by simpa [segBlk] using (portOccs_flip_mem_seg W hkd).1⟩

/-- The block of the second half of a cup is the block of the first half at the flipped occurrence. -/
theorem segBlk_true_flip (Q o P : ℕ) (b : Bool) (kd : ℕ × Bool) :
    segBlk W Q o true (P, b) kd = segBlk W Q o false (P, false) ((W.word P).length - kd.1 - (W.word Q).length, !kd.2) :=
  rfl

/-! ## Chains in a composite -/

theorem occAt_comp_left_seg {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W f Q B) : OccAt W (.comp f g) Q B := by
  obtain ⟨e, he, h₁, h₂⟩ := h
  exact ⟨e, by simp only [leavesFrom]; exact List.mem_append_left _ he, h₁, h₂⟩

theorem chainStep_comp_left_seg {f g : CExpr S} {Q : ℕ} {B B' : OccBlock} (h : ChainStep W f Q B B') :
    ChainStep W (.comp f g) Q B B' := by
  rcases h with ⟨l, s, t, h₁, h₂⟩ | ⟨T, Sr, h₁, h₂⟩
  · exact Or.inl ⟨l, s, t, by simp only [leavesFrom]; exact List.mem_append_left _ h₁, h₂⟩
  · exact Or.inr ⟨T, Sr, by simp only [compPairs]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h₁), h₂⟩

theorem chainLinked_comp_left {f g : CExpr S} {Q : ℕ} {B B' : OccBlock} (h : ChainLinked W f Q B B') :
    ChainLinked W (.comp f g) Q B B' := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨occAt_comp_left_seg W hab.1, occAt_comp_left_seg W hab.2.1,
      chainStep_comp_left_seg W hab.2.2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **A band at a composite**: two occurrences whose letters stand at the same places of the target of its first arm
and of the source of its second. -/
theorem chainStep_comp_pair {f g : CExpr S} {Q : ℕ} {B B' : OccBlock}
    (h : ∀ p < (W.word Q).length, ∃ (k : ℕ) (a b : Bool), (runTgt W f 0)[k]? = some (blockLetter W Q B p, a) ∧
      (runSrc W g (leafCount f))[k]? = some (blockLetter W Q B' p, b)) :
    ChainStep W (.comp f g) Q B B' := by
  refine Or.inr ⟨(runTgt W f 0).map Prod.fst, (runSrc W g (0 + leafCount f)).map Prod.fst, ?_, fun p hp => ?_⟩
  · simp only [compPairs]; exact List.mem_cons_self
  · obtain ⟨k, a, b, h₁, h₂⟩ := h p hp
    exact ⟨k, by rw [List.getElem?_map, h₁]; rfl, by rw [Nat.zero_add, List.getElem?_map, h₂]; rfl⟩

theorem chainLinked_rel {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (h₁ : OccAt W c Q B) (h₂ : OccAt W c Q B')
    (h : ChainStep W c Q B B') : ChainLinked W c Q B B' := Relation.EqvGen.rel _ _ ⟨h₁, h₂, h⟩

end Generic

/-! ## Lists of segments -/

section Lists

variable (W : WordProgram)

/-- The shape of a segment: its port, where it comes from, its place in the first target. -/
def TgtSeg.shape (s : TgtSeg) : (ℕ × Bool) × Option (ℕ × Bool × ℕ) × ℕ := (s.port, s.org, s.pos)

/-- **The segments of identities on the ports of segments**, from the leaf `o` on. -/
def relabelSegs : List TgtSeg → ℕ → List TgtSeg
  | [], _ => []
  | s :: ss, o => { s with leaf := o, rev := false } :: relabelSegs ss (o + 1)

theorem relabelSegs_shape : ∀ (S : List TgtSeg) (o : ℕ), (relabelSegs S o).map TgtSeg.shape = S.map TgtSeg.shape
  | [], _ => rfl
  | s :: S, o => by simp [relabelSegs, relabelSegs_shape S, TgtSeg.shape]

theorem relabelSegs_port (S : List TgtSeg) (o : ℕ) : (relabelSegs S o).map TgtSeg.port = S.map TgtSeg.port := by
  have := congrArg (List.map Prod.fst) (relabelSegs_shape S o)
  simpa [List.map_map, Function.comp_def, TgtSeg.shape] using this

theorem length_relabelSegs (S : List TgtSeg) (o : ℕ) : (relabelSegs S o).length = S.length := by
  have := congrArg List.length (relabelSegs_shape S o); simpa using this

theorem relabelSegs_rev : ∀ (S : List TgtSeg) (o : ℕ), ∀ s ∈ relabelSegs S o, s.rev = false
  | [], _, s, h => by simp [relabelSegs] at h
  | t :: S, o, s, h => by
    simp only [relabelSegs, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact relabelSegs_rev S _ s h

/-- The number of letters of segments depends only on their ports. -/
theorem length_flatMap_segLetters : ∀ S : List TgtSeg,
    (S.flatMap (segLetters W)).length = (S.map fun s => (W.word s.port.1).length).sum
  | [] => rfl
  | s :: S => by simp [length_segLetters, length_flatMap_segLetters S]

theorem length_flatMap_segLetters_eq {S S' : List TgtSeg} (h : S.map TgtSeg.port = S'.map TgtSeg.port) :
    (S.flatMap (segLetters W)).length = (S'.flatMap (segLetters W)).length := by
  rw [length_flatMap_segLetters, length_flatMap_segLetters]
  have : (S.map fun s => (W.word s.port.1).length) = (S'.map fun s => (W.word s.port.1).length) := by
    have := congrArg (List.map fun π : ℕ × Bool => (W.word π.1).length) h
    simpa [List.map_map, Function.comp_def] using this
  rw [this]

/-- The letters of the segment `i` stand after the letters of the segments before it. -/
theorem getElem?_flatMap_start {α β : Type} (g : α → List β) : ∀ (L : List α) (i : ℕ) (hi : i < L.length) (j : ℕ),
    (L.flatMap g)[((L.take i).flatMap g).length + j]? = if j < (g L[i]).length then (g L[i])[j]? else
      (L.flatMap g)[((L.take i).flatMap g).length + j]?
  | [], i, hi, _ => by simp at hi
  | a :: L, 0, _, j => by
    simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add, List.getElem_cons_zero,
      List.flatMap_cons]
    split
    · rw [List.getElem?_append_left (by assumption)]
    · rfl
  | a :: L, i + 1, hi, j => by
    have ih := getElem?_flatMap_start g L i (by simp at hi; omega) j
    simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, List.getElem_cons_succ]
    split
    · rename_i hj
      rw [if_pos hj] at ih
      rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ih]
    · rfl

theorem getElem?_flatMap_at {α β : Type} (g : α → List β) (L : List α) (i : ℕ) (hi : i < L.length) {j : ℕ}
    (hj : j < (g L[i]).length) :
    (L.flatMap g)[((L.take i).flatMap g).length + j]? = (g L[i])[j]? := by
  rw [getElem?_flatMap_start g L i hi j, if_pos hj]

/-- **The segments of the first target**: the ports of the target, each at its place. -/
def virtSegs : List (ℕ × Bool) → ℕ → List TgtSeg
  | [], _ => []
  | π :: ps, j => ⟨0, π, false, none, j⟩ :: virtSegs ps (j + (W.word π.1).length)

theorem virtSegs_port : ∀ (ps : List (ℕ × Bool)) (j : ℕ), (virtSegs W ps j).map TgtSeg.port = ps
  | [], _ => rfl
  | π :: ps, j => by simp [virtSegs, virtSegs_port ps]

theorem virtSegs_org : ∀ (ps : List (ℕ × Bool)) (j : ℕ), ∀ s ∈ virtSegs W ps j, s.org = none
  | [], _, s, h => by simp [virtSegs] at h
  | π :: ps, j, s, h => by
    simp only [virtSegs, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact virtSegs_org ps _ s h

/-- The segment `i` of the first target stands at its place. -/
theorem virtSegs_pos : ∀ (ps : List (ℕ × Bool)) (j i : ℕ) (hi : i < (virtSegs W ps j).length),
    ((virtSegs W ps j)[i]).pos = j + (((virtSegs W ps j).take i).flatMap (segLetters W)).length
  | [], _, i, hi => by simp [virtSegs] at hi
  | π :: ps, j, 0, _ => by simp [virtSegs]
  | π :: ps, j, i + 1, hi => by
    simp only [virtSegs, List.getElem_cons_succ, List.take_succ_cons, List.flatMap_cons, List.length_append,
      length_segLetters]
    rw [virtSegs_pos ps _ i (by simpa [virtSegs] using hi)]
    omega

end Lists

/-! ## The segments of a chain of placed cups -/

section Chain

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} (W : WordProgram)

theorem runTgt_idPorts_cons_seg (hz : (portWordAt W (Cat.emptyAddr ws, false)).length = 0) (p : ℕ × Bool)
    (ps : List (ℕ × Bool)) (o : ℕ) :
    runTgt W (Cat.idPorts ws (p :: ps)) o =
      lettersAt o (portWordAt W p).length false ++ runTgt W (Cat.idPorts ws ps) (o + 1) := by
  cases ps with
  | nil => simp [PlusCatalogue.idPorts, runTgt, lettersAt, hz]
  | cons q qs => simp [PlusCatalogue.idPorts, runTgt, leafCount]

theorem runTgt_idPorts_relabel (hz : (portWordAt W (Cat.emptyAddr ws, false)).length = 0) :
    ∀ (S : List TgtSeg) (o : ℕ),
      runTgt W (Cat.idPorts ws (S.map TgtSeg.port)) o = (relabelSegs S o).flatMap (segLetters W)
  | [], o => by simp [PlusCatalogue.idPorts, runTgt, lettersAt, hz, relabelSegs]
  | s :: S, o => by
    rw [List.map_cons, runTgt_idPorts_cons_seg W hz, runTgt_idPorts_relabel hz S]
    simp [relabelSegs, segLetters]

theorem leaves_idPorts_relabel : ∀ (S : List TgtSeg) (o : ℕ), ∀ s ∈ relabelSegs S o,
    (s.leaf, CExpr.identity s.port) ∈ leavesFrom (Cat.idPorts ws (S.map TgtSeg.port)) o
  | [], _, s, h => by simp [relabelSegs] at h
  | t :: S, o, s, h => by
    simp only [relabelSegs, List.mem_cons] at h
    cases S with
    | nil =>
      simp only [relabelSegs, List.not_mem_nil, or_false] at h
      subst h; simp [PlusCatalogue.idPorts, leavesFrom]
    | cons u S =>
      rcases h with rfl | h
      · simp [PlusCatalogue.idPorts, leavesFrom]
      · have := leaves_idPorts_relabel (u :: S) (o + 1) s h
        simp only [List.map_cons, PlusCatalogue.idPorts, leavesFrom, leafCount] at this ⊢
        exact List.mem_append_right _ this

theorem leaves_idPorts_cases : ∀ (S : List TgtSeg) (o : ℕ), ∀ e ∈ leavesFrom (Cat.idPorts ws (S.map TgtSeg.port)) o,
    (∃ s ∈ relabelSegs S o, e = (s.leaf, CExpr.identity s.port)) ∨
      (S = [] ∧ e = (o, CExpr.identity (Cat.emptyAddr ws, false)))
  | [], o, e, h => by simp [PlusCatalogue.idPorts, leavesFrom] at h; exact Or.inr ⟨rfl, h⟩
  | t :: S, o, e, h => by
    cases S with
    | nil =>
      simp [PlusCatalogue.idPorts, leavesFrom] at h
      exact Or.inl ⟨{ t with leaf := o, rev := false }, by simp [relabelSegs], by rw [h]⟩
    | cons u S =>
      simp only [List.map_cons, PlusCatalogue.idPorts, leavesFrom, leafCount, List.mem_append,
        List.mem_singleton] at h
      rcases h with rfl | h
      · exact Or.inl ⟨{ t with leaf := o, rev := false }, by simp [relabelSegs], rfl⟩
      · rcases leaves_idPorts_cases (u :: S) (o + 1) e (by simpa [PlusCatalogue.idPorts] using h) with
          ⟨s, hs, rfl⟩ | ⟨h₁, -⟩
        · exact Or.inl ⟨s, List.mem_cons_of_mem _ hs, rfl⟩
        · cases h₁

end Chain

/-! ## The invariant of the segments -/

section Inv

variable {n : ℕ} {S : CouponSignature n}

theorem leavesFrom_lt : ∀ (c : CExpr S) (o : ℕ), ∀ e ∈ leavesFrom c o, e.1 < o + leafCount c
  | .comp f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      simp only [leafCount]
      rcases he with he | he
      · have := leavesFrom_lt f o e he; omega
      · have := leavesFrom_lt g _ e he; omega
  | .tensor f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      simp only [leafCount]
      rcases he with he | he
      · have := leavesFrom_lt f o e he; omega
      · have := leavesFrom_lt g _ e he; omega
  | .occ _, o, e, he => by simp [leavesFrom] at he; rw [he]; simp [leafCount]
  | .read _, o, e, he => by simp [leavesFrom] at he; rw [he]; simp [leafCount]
  | .table _ _ _, o, e, he => by simp [leavesFrom] at he; rw [he]; simp [leafCount]
  | .identity _, o, e, he => by simp [leavesFrom] at he; rw [he]; simp [leafCount]
  | .cup _, o, e, he => by simp [leavesFrom] at he; rw [he]; simp [leafCount]
  | .cap _, o, e, he => by simp [leavesFrom] at he; rw [he]; simp [leafCount]
  | .select _, o, e, he => by simp [leavesFrom] at he; rw [he]; simp [leafCount]

variable (W : WordProgram)

theorem occAt_comp_cases {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W (.comp f g) Q B) :
    OccAt W f Q B ∨ ∃ e ∈ leavesFrom g (leafCount f), e.1 = B.leaf ∧ ∃ bp ∈ leafPorts W e.2, bp.1 = B.port ∧
      (B.off, B.rev) ∈ portOccs W Q bp.2 := by
  obtain ⟨e, he, h₁, h₂⟩ := h
  simp only [leavesFrom, List.mem_append, Nat.zero_add] at he
  rcases he with he | he
  · exact Or.inl ⟨e, he, h₁, h₂⟩
  · exact Or.inr ⟨e, he, h₁, h₂⟩

/-- An occurrence at a leaf of an identity is the occurrence of its port. -/
theorem occ_identity_eq {o : ℕ} {π : ℕ × Bool} {Q : ℕ} {B : OccBlock} (h₁ : o = B.leaf)
    (h₂ : ∃ bp ∈ leafPorts W (CExpr.identity (S := S) π), bp.1 = B.port ∧ (B.off, B.rev) ∈ portOccs W Q bp.2) :
    B = segBlk W Q o false π (B.off, B.rev) ∧ (B.off, B.rev) ∈ portOccs W Q π := by
  obtain ⟨bp, hbp, h₃, h₄⟩ := h₂
  simp [leafPorts] at hbp; subst hbp
  refine ⟨?_, h₄⟩
  obtain ⟨l, pt, of, rv⟩ := B
  simp only at h₁ h₃; subst h₁; subst h₃; rfl

theorem occ_cup_eq {o : ℕ} {π : ℕ × Bool} {Q : ℕ} {B : OccBlock} (h₁ : o = B.leaf)
    (h₂ : ∃ bp ∈ leafPorts W (CExpr.cup (S := S) π), bp.1 = B.port ∧ (B.off, B.rev) ∈ portOccs W Q bp.2) :
    B = segBlk W Q o false π (B.off, B.rev) ∧ (B.off, B.rev) ∈ portOccs W Q π := by
  obtain ⟨bp, hbp, h₃, h₄⟩ := h₂
  simp [leafPorts] at hbp; subst hbp
  refine ⟨?_, h₄⟩
  obtain ⟨l, pt, of, rv⟩ := B
  simp only at h₁ h₃; subst h₁; subst h₃; rfl

theorem segPlace_lt (Q : ℕ) {kd : ℕ × Bool} {m : ℕ} (hkd : kd.1 + (W.word Q).length ≤ m) {p : ℕ}
    (hp : p < (W.word Q).length) : segPlace W Q kd p < m := by
  unfold segPlace; split <;> omega

end Inv

section ChainInv

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} (W : WordProgram) (Q : ℕ)

/-- **The leaf of a segment**: the cup whose second half it is, or an identity or a cup on its port. -/
def SegLeaf (E : CExpr P.R.signature) (s : TgtSeg) : Prop :=
  (s.rev = true ∧ s.port.2 = true ∧ (s.leaf, CExpr.cup (s.port.1, false)) ∈ leavesFrom E 0) ∨
  (s.rev = false ∧ ((s.leaf, CExpr.identity s.port) ∈ leavesFrom E 0 ∨ (s.leaf, CExpr.cup s.port) ∈ leavesFrom E 0))

theorem SegLeaf.occAt {E : CExpr P.R.signature} {s : TgtSeg} (h : SegLeaf E s) {kd : ℕ × Bool}
    (hkd : kd ∈ portOccs W Q s.port) : OccAt W E Q (segBlk W Q s.leaf s.rev s.port kd) := by
  rcases h with ⟨hr, hp, hl⟩ | ⟨hr, hl | hl⟩
  · have e : s.port = (s.port.1, true) := Prod.ext rfl hp
    rw [hr, e]; rw [e] at hkd
    exact occAt_segBlk_cupB W hl hkd
  · rw [hr]; exact occAt_segBlk_id W hl hkd
  · rw [hr]; exact occAt_segBlk_cup W hl hkd

theorem SegLeaf.comp_left {E : CExpr P.R.signature} {g : CExpr P.R.signature} {s : TgtSeg} (h : SegLeaf E s) :
    SegLeaf (.comp E g) s := by
  have hm : ∀ e, e ∈ leavesFrom E 0 → e ∈ leavesFrom (.comp E g) 0 := fun e he => by
    simp only [leavesFrom]; exact List.mem_append_left _ he
  rcases h with ⟨hr, hp, hl⟩ | ⟨hr, hl | hl⟩
  · exact Or.inl ⟨hr, hp, hm _ hl⟩
  · exact Or.inr ⟨hr, Or.inl (hm _ hl)⟩
  · exact Or.inr ⟨hr, Or.inr (hm _ hl)⟩

/-- **Where the occurrence `kd` of a segment is chained to**: for a segment of a cup, to the occurrence in the cup; for
a segment of the first target, to every occurrence in the first expression at its places. -/
def OrgLink (E₀ E : CExpr P.R.signature) (s : TgtSeg) (kd : ℕ × Bool) : Prop :=
  match s.org with
  | some (ℓ, h, _) => ChainLinked W E Q (segBlk W Q s.leaf s.rev s.port kd) (segBlk W Q ℓ h s.port kd)
  | none => ∀ X : OccBlock, OccAt W E₀ Q X →
      (∀ p < (W.word Q).length, ∃ b, (runTgt W E₀ 0)[s.pos + segPlace W Q kd p]? = some (blockLetter W Q X p, b)) →
      ChainLinked W E Q (segBlk W Q s.leaf s.rev s.port kd) X

theorem OrgLink.comp_left {E₀ E g : CExpr P.R.signature} {s : TgtSeg} {kd : ℕ × Bool} (h : OrgLink W Q E₀ E s kd) :
    OrgLink W Q E₀ (.comp E g) s kd := by
  unfold OrgLink at h ⊢
  split
  · rename_i ℓ hh k e; rw [e] at h; exact chainLinked_comp_left W h
  · rename_i e; rw [e] at h
    exact fun X hX hp => chainLinked_comp_left W (h X hX hp)

/-- **The segments of an expression with placed cups on the first expression `E₀`**: its target is read by the
segments, each at its leaf; each occurrence in a segment is chained to where it comes from; the cups of the segments
are leaves; and every occurrence at a leaf after those of `E₀` is chained to an occurrence in a segment. -/
structure SegInv (E₀ E : CExpr P.R.signature) (segs : List TgtSeg) : Prop where
  layout : runTgt W E 0 = segs.flatMap (segLetters W)
  leaf : ∀ s ∈ segs, SegLeaf E s
  link : ∀ s ∈ segs, ∀ kd ∈ portOccs W Q s.port, OrgLink W Q E₀ E s kd
  org : ∀ s ∈ segs, ∀ ℓ h k, s.org = some (ℓ, h, k) →
    (ℓ, CExpr.cup (s.port.1, false)) ∈ leavesFrom E 0 ∧ s.port.2 = h
  placed : ∀ B, OccAt W E Q B → leafCount E₀ ≤ B.leaf →
    ∃ s ∈ segs, ∃ kd ∈ portOccs W Q s.port, ChainLinked W E Q B (segBlk W Q s.leaf s.rev s.port kd)
  sub : ∀ X, OccAt W E₀ Q X → OccAt W E Q X

/-- **The segments after one more placed cup**: identities on the segments before the cut, the two halves of the cup,
identities on the segments after the cut. -/
def stepSegs (segs : List TgtSeg) (a L lA : ℕ) (y : ℕ × Bool) (k : ℕ) : List TgtSeg :=
  relabelSegs (segs.take a) L ++ ⟨L + lA, y, false, some (L + lA, false, k), 0⟩ ::
    ⟨L + lA, (y.1, true), true, some (L + lA, true, k), 0⟩ :: relabelSegs (segs.drop a) (L + lA + 1)

/-- The identities of a placed cup, one for each segment before it. -/
def idSegs (segs : List TgtSeg) (a L lA : ℕ) : List TgtSeg :=
  relabelSegs (segs.take a) L ++ relabelSegs (segs.drop a) (L + lA + 1)

theorem idSegs_shape (segs : List TgtSeg) (a L lA : ℕ) :
    (idSegs segs a L lA).map TgtSeg.shape = segs.map TgtSeg.shape := by
  unfold idSegs
  rw [List.map_append, relabelSegs_shape, relabelSegs_shape, ← List.map_append, List.take_append_drop]

theorem idSegs_port (segs : List TgtSeg) (a L lA : ℕ) :
    (idSegs segs a L lA).map TgtSeg.port = segs.map TgtSeg.port := by
  have := congrArg (List.map Prod.fst) (idSegs_shape segs a L lA)
  simpa [List.map_map, Function.comp_def, TgtSeg.shape] using this

theorem length_idSegs (segs : List TgtSeg) (a L lA : ℕ) : (idSegs segs a L lA).length = segs.length := by
  have := congrArg List.length (idSegs_shape segs a L lA); simpa using this

theorem idSegs_getElem_shape (segs : List TgtSeg) (a L lA : ℕ) (i : ℕ) (hi : i < segs.length) :
    ((idSegs segs a L lA)[i]'(by rw [length_idSegs]; exact hi)).shape = segs[i].shape := by
  have h := congrArg (fun l => l[i]?) (idSegs_shape segs a L lA)
  simp only [List.getElem?_map] at h
  rw [List.getElem?_eq_getElem (by rw [length_idSegs]; exact hi), List.getElem?_eq_getElem hi] at h
  simpa using h

theorem idSegs_sub (segs : List TgtSeg) (a L lA : ℕ) (y : ℕ × Bool) (k : ℕ) :
    ∀ s ∈ idSegs segs a L lA, s ∈ stepSegs segs a L lA y k := by
  intro s hs
  unfold idSegs at hs; unfold stepSegs
  rcases List.mem_append.mp hs with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

theorem idSegs_rev (segs : List TgtSeg) (a L lA : ℕ) : ∀ s ∈ idSegs segs a L lA, s.rev = false := by
  intro s hs
  unfold idSegs at hs
  rcases List.mem_append.mp hs with h | h
  · exact relabelSegs_rev _ _ s h
  · exact relabelSegs_rev _ _ s h

section Step

variable (hz : (portWordAt W (Cat.emptyAddr ws, false)).length = 0)
  (hE : portOccs W Q (Cat.emptyAddr ws, false) = [])
  {E : CExpr P.R.signature} {segs : List TgtSeg} {A B : List (ℕ × Bool)} {y : ℕ × Bool}
  (hAB : segs.map TgtSeg.port = A ++ B) (hy : y.2 = false)

theorem take_ports {segs : List TgtSeg} {A B : List (ℕ × Bool)} (hAB : segs.map TgtSeg.port = A ++ B) :
    (segs.take A.length).map TgtSeg.port = A := by
  rw [List.map_take, hAB, List.take_left]

theorem drop_ports {segs : List TgtSeg} {A B : List (ℕ × Bool)} (hAB : segs.map TgtSeg.port = A ++ B) :
    (segs.drop A.length).map TgtSeg.port = B := by
  rw [List.map_drop, hAB, List.drop_left]

include hz hAB

theorem runSrc_step_segs (k : ℕ) :
    runSrc W (Cat.cupStepM ws A y B) (leafCount E) =
      (idSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A))).flatMap (segLetters W) := by
  rw [PlusCatalogue.runSrc_cupStepM]
  conv_lhs => rw [← take_ports hAB, ← drop_ports hAB]
  rw [runTgt_idPorts_relabel W hz, runTgt_idPorts_relabel W hz, take_ports hAB]
  unfold idSegs; rw [List.flatMap_append]

include hy in
theorem runTgt_step_segs (k : ℕ) :
    runTgt W (.comp E (Cat.cupStepM ws A y B)) 0 =
      (stepSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)) y k).flatMap (segLetters W) := by
  rw [PlusCatalogue.runTgt_cupStep, PlusCatalogue.runTgt_cupStepM]
  conv_lhs => rw [← take_ports hAB, ← drop_ports hAB]
  rw [runTgt_idPorts_relabel W hz, runTgt_idPorts_relabel W hz, take_ports hAB]
  unfold stepSegs
  have hl : (portWordAt W (y.1, true)).length = (portWordAt W y).length := by
    rw [portWordAt_length, portWordAt_length]
  simp [segLetters, hl, List.append_assoc]

theorem leaves_step :
    leavesFrom (Cat.cupStepM ws A y B) (leafCount E) = leavesFrom (Cat.idPorts ws A) (leafCount E) ++
      (leafCount E + leafCount (Cat.idPorts ws A), CExpr.cup y) ::
        leavesFrom (Cat.idPorts ws B) (leafCount E + leafCount (Cat.idPorts ws A) + 1) := by
  simp [PlusCatalogue.cupStepM, leavesFrom, leafCount, Nat.add_assoc]

/-- The identity of a segment of a placed cup is a leaf. -/
theorem idSegs_leaf : ∀ s ∈ idSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)),
    (s.leaf, CExpr.identity s.port) ∈ leavesFrom (Cat.cupStepM ws A y B) (leafCount E) := by
  intro s hs
  rw [leaves_step W hz hAB]
  unfold idSegs at hs
  rcases List.mem_append.mp hs with h | h
  · have := leaves_idPorts_relabel (Cat := Cat) (ws := ws) _ _ s h
    rw [take_ports hAB] at this
    exact List.mem_append_left _ this
  · have := leaves_idPorts_relabel (Cat := Cat) (ws := ws) _ _ s h
    rw [drop_ports hAB] at this
    exact List.mem_append_right _ (List.mem_cons_of_mem _ this)

/-- **The band from a segment to its identity at a placed cup.** -/
theorem step_band (k : ℕ) {i : ℕ} (hi : i < segs.length) {kd : ℕ × Bool} (hkd : kd ∈ portOccs W Q segs[i].port)
    (X : OccBlock) (hX : ∀ p < (W.word Q).length, ∃ b,
      (runTgt W E 0)[((segs.take i).flatMap (segLetters W)).length + segPlace W Q kd p]? =
        some (blockLetter W Q X p, b)) :
    ChainStep W (.comp E (Cat.cupStepM ws A y B)) Q X
      (segBlk W Q ((idSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)))[i]'(by
        rw [length_idSegs]; exact hi)).leaf false segs[i].port kd) := by
  set I := idSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A))
  have hiI : i < I.length := by rw [length_idSegs]; exact hi
  have hsh : I[i].shape = segs[i].shape := idSegs_getElem_shape segs _ _ _ i hi
  have hport : I[i].port = segs[i].port := congrArg Prod.fst hsh
  have hrev : I[i].rev = false := idSegs_rev segs _ _ _ _ (List.getElem_mem hiI)
  have hst : ((I.take i).flatMap (segLetters W)).length = ((segs.take i).flatMap (segLetters W)).length := by
    apply length_flatMap_segLetters_eq
    rw [List.map_take, List.map_take, idSegs_port]
  have hb := portOccs_bound W Q _ kd hkd
  rw [portWordAt_length] at hb
  apply chainStep_comp_pair
  intro p hp
  obtain ⟨b, hb'⟩ := hX p hp
  refine ⟨((segs.take i).flatMap (segLetters W)).length + segPlace W Q kd p, b, false, hb', ?_⟩
  rw [runSrc_step_segs W hz hAB k, ← hst, getElem?_flatMap_at _ _ _ hiI (by
    rw [length_segLetters, hport]; exact segPlace_lt W Q hb hp)]
  have := segLetters_blk W Q I[i] (kd := kd) (by rw [hport]; exact hb) hp
  rw [this, hrev, hport]

theorem stepSegs_cases (k : ℕ) {s : TgtSeg}
    (hs : s ∈ stepSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)) y k) :
    s ∈ idSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)) ∨
      s = ⟨leafCount E + leafCount (Cat.idPorts ws A), y, false,
        some (leafCount E + leafCount (Cat.idPorts ws A), false, k), 0⟩ ∨
      s = ⟨leafCount E + leafCount (Cat.idPorts ws A), (y.1, true), true,
        some (leafCount E + leafCount (Cat.idPorts ws A), true, k), 0⟩ := by
  unfold stepSegs at hs; unfold idSegs
  simp only [List.mem_append, List.mem_cons] at hs
  rcases hs with h | h | h | h
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl (List.mem_append_right _ h)

include hy in
/-- The leaves of the segments after one more placed cup. -/
theorem stepSegs_leaf (k : ℕ) : ∀ s ∈ stepSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)) y k,
    (s ∈ idSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)) → False) →
      SegLeaf (.comp E (Cat.cupStepM ws A y B)) s := by
  intro s hs hn
  have hm : ∀ e, e ∈ leavesFrom (Cat.cupStepM ws A y B) (leafCount E) →
      e ∈ leavesFrom (CExpr.comp E (Cat.cupStepM ws A y B)) 0 := fun e he => by
    simp only [leavesFrom, Nat.zero_add]; exact List.mem_append_right _ he
  have hc : (leafCount E + leafCount (Cat.idPorts ws A), CExpr.cup y) ∈
      leavesFrom (Cat.cupStepM ws A y B) (leafCount E) := by
    rw [leaves_step W hz hAB]; simp
  have ey : y = (y.1, false) := Prod.ext rfl hy
  rcases stepSegs_cases W hz hAB k hs with h | rfl | rfl
  · exact absurd h hn
  · exact Or.inr ⟨rfl, Or.inr (hm _ hc)⟩
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    simp only; rw [← ey]; exact hm _ hc

/-- **An occurrence at a leaf of a placed cup is an occurrence in one of its segments.** -/
theorem placed_step (hE : portOccs W Q (Cat.emptyAddr ws, false) = []) (k : ℕ) {X : OccBlock}
    {e : ℕ × CExpr P.R.signature} (he : e ∈ leavesFrom (Cat.cupStepM ws A y B) (leafCount E)) (h₁ : e.1 = X.leaf)
    (h₂ : ∃ bp ∈ leafPorts W e.2, bp.1 = X.port ∧ (X.off, X.rev) ∈ portOccs W Q bp.2) :
    ∃ s ∈ stepSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)) y k,
      ∃ kd ∈ portOccs W Q s.port, X = segBlk W Q s.leaf s.rev s.port kd := by
  rw [leaves_step W hz hAB] at he
  have hid : ∀ (S : List TgtSeg) (o : ℕ), (∀ s ∈ relabelSegs S o,
      s ∈ stepSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)) y k) →
      e ∈ leavesFrom (Cat.idPorts ws (S.map TgtSeg.port)) o →
      ∃ s ∈ stepSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)) y k,
        ∃ kd ∈ portOccs W Q s.port, X = segBlk W Q s.leaf s.rev s.port kd := by
    intro S o hS he'
    rcases leaves_idPorts_cases (Cat := Cat) (ws := ws) S o e he' with ⟨s, hs, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨e₁, e₂⟩ := occ_identity_eq W h₁ h₂
      refine ⟨s, hS s hs, _, e₂, ?_⟩
      rw [relabelSegs_rev S o s hs]; exact e₁
    · obtain ⟨-, e₂⟩ := occ_identity_eq W h₁ h₂
      rw [hE] at e₂; cases e₂
  rcases List.mem_append.mp he with he | he
  · rw [← take_ports hAB] at he
    exact hid _ _ (fun s hs => by unfold stepSegs; exact List.mem_append_left _ hs) he
  · rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨e₁, e₂⟩ := occ_cup_eq W h₁ h₂
      exact ⟨⟨leafCount E + leafCount (Cat.idPorts ws A), y, false,
        some (leafCount E + leafCount (Cat.idPorts ws A), false, k), 0⟩, by unfold stepSegs; simp, _, e₂, e₁⟩
    · rw [← drop_ports hAB] at he
      exact hid _ _ (fun s hs => by
        unfold stepSegs; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))) he

include hy in
/-- **One more placed cup keeps the invariant of the segments.** -/
theorem segInv_step (hE : portOccs W Q (Cat.emptyAddr ws, false) = []) {E₀ : CExpr P.R.signature}
    (hI : SegInv W Q E₀ E segs) (k : ℕ) :
    SegInv W Q E₀ (.comp E (Cat.cupStepM ws A y B))
      (stepSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)) y k) := by
  set L := leafCount E
  set lA := leafCount (Cat.idPorts ws A)
  set I := idSegs segs A.length L lA
  have hmS : ∀ e, e ∈ leavesFrom (Cat.cupStepM ws A y B) L →
      e ∈ leavesFrom (CExpr.comp E (Cat.cupStepM ws A y B)) 0 := fun e he => by
    simp only [leavesFrom, Nat.zero_add]; exact List.mem_append_right _ he
  have hmE : ∀ e, e ∈ leavesFrom E 0 → e ∈ leavesFrom (CExpr.comp E (Cat.cupStepM ws A y B)) 0 := fun e he => by
    simp only [leavesFrom]; exact List.mem_append_left _ he
  -- the identity of the segment `i` and the band to it
  have hI' : ∀ s ∈ I, ∃ (i : ℕ) (hi : i < segs.length), s = I[i]'(by rw [length_idSegs]; exact hi) := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ⟨i, by rw [length_idSegs] at hi; exact hi, rfl⟩
  have hband : ∀ (i : ℕ) (hi : i < segs.length) (kd : ℕ × Bool), kd ∈ portOccs W Q segs[i].port →
      ChainLinked W (.comp E (Cat.cupStepM ws A y B)) Q
        (segBlk W Q segs[i].leaf segs[i].rev segs[i].port kd)
        (segBlk W Q (I[i]'(by rw [length_idSegs]; exact hi)).leaf (I[i]'(by rw [length_idSegs]; exact hi)).rev
          (I[i]'(by rw [length_idSegs]; exact hi)).port kd) := by
    intro i hi kd hkd
    have hsh := idSegs_getElem_shape segs A.length L lA i hi
    have hport : (I[i]'(by rw [length_idSegs]; exact hi)).port = segs[i].port := congrArg Prod.fst hsh
    have hrev : (I[i]'(by rw [length_idSegs]; exact hi)).rev = false :=
      idSegs_rev segs _ _ _ _ (List.getElem_mem _)
    have hb := portOccs_bound W Q _ kd hkd
    rw [portWordAt_length] at hb
    have hseg : SegLeaf E segs[i] := hI.leaf _ (List.getElem_mem hi)
    refine chainLinked_rel W (occAt_comp_left_seg W (hseg.occAt W Q hkd)) ?_ ?_
    · rw [hrev, hport]
      exact occAt_segBlk_id W (hmS _ (by
        have := idSegs_leaf W hz hAB (y := y) _ (List.getElem_mem (l := I) (by rw [length_idSegs]; exact hi))
        rw [hport] at this; exact this)) hkd
    · rw [hrev, hport]
      refine step_band W Q hz hAB k hi hkd _ fun p hp => ⟨segs[i].rev, ?_⟩
      rw [hI.layout, getElem?_flatMap_at _ _ _ hi (by rw [length_segLetters]; exact segPlace_lt W Q hb hp)]
      exact segLetters_blk W Q segs[i] hb hp
  refine ⟨runTgt_step_segs W hz hAB hy k, fun s hs => ?_, fun s hs kd hkd => ?_, fun s hs ℓ h k' ho => ?_,
    fun X hX hle => ?_, fun X hX => occAt_comp_left_seg W (hI.sub X hX)⟩
  · by_cases hsI : s ∈ I
    · refine Or.inr ⟨idSegs_rev segs _ _ _ s hsI, Or.inl (hmS _ (idSegs_leaf W hz hAB s hsI))⟩
    · exact stepSegs_leaf W hz hAB hy k s hs hsI
  · rcases stepSegs_cases W hz hAB k hs with hsI | rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := hI' s hsI
      have hsh := idSegs_getElem_shape segs A.length L lA i hi
      have hport : (I[i]'(by rw [length_idSegs]; exact hi)).port = segs[i].port := congrArg Prod.fst hsh
      have horg : (I[i]'(by rw [length_idSegs]; exact hi)).org = segs[i].org := congrArg (fun z => z.2.1) hsh
      have hpos : (I[i]'(by rw [length_idSegs]; exact hi)).pos = segs[i].pos := congrArg (fun z => z.2.2) hsh
      rw [hport] at hkd
      have hl := hI.link _ (List.getElem_mem hi) kd hkd
      have hb := hband i hi kd hkd
      unfold OrgLink at hl ⊢
      rw [horg, hport, hpos]
      rw [hport] at hb
      split
      · rename_i ℓ h k' e; rw [e] at hl
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hb) (chainLinked_comp_left W hl)
      · rename_i e; rw [e] at hl
        exact fun X hX hp => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hb)
          (chainLinked_comp_left W (hl X hX hp))
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.refl _
  · rcases stepSegs_cases W hz hAB k hs with hsI | rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := hI' s hsI
      have hsh := idSegs_getElem_shape segs A.length L lA i hi
      have hport : (I[i]'(by rw [length_idSegs]; exact hi)).port = segs[i].port := congrArg Prod.fst hsh
      have horg : (I[i]'(by rw [length_idSegs]; exact hi)).org = segs[i].org := congrArg (fun z => z.2.1) hsh
      rw [horg] at ho; rw [hport]
      obtain ⟨h₁, h₂⟩ := hI.org _ (List.getElem_mem hi) ℓ h k' ho
      exact ⟨hmE _ h₁, h₂⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, -⟩ := ho
      refine ⟨hmS _ ?_, hy⟩
      rw [leaves_step W hz hAB]
      have ey : (y.1, false) = y := Prod.ext rfl hy.symm
      simp [ey]
    · simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, -⟩ := ho
      refine ⟨hmS _ ?_, rfl⟩
      rw [leaves_step W hz hAB]
      have ey : (y.1, false) = y := Prod.ext rfl hy.symm
      simp [ey]
  · rcases occAt_comp_cases W hX with hX' | ⟨e, he, h₁, h₂⟩
    · obtain ⟨t, ht, kd, hkd, hl⟩ := hI.placed X hX' hle
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hsh := idSegs_getElem_shape segs A.length L lA i hi
      have hport : (I[i]'(by rw [length_idSegs]; exact hi)).port = segs[i].port := congrArg Prod.fst hsh
      refine ⟨I[i]'(by rw [length_idSegs]; exact hi), idSegs_sub segs _ _ _ y k _ (List.getElem_mem _), kd,
        by rw [hport]; exact hkd, ?_⟩
      exact Relation.EqvGen.trans _ _ _ (chainLinked_comp_left W hl) (hband i hi kd hkd)
    · obtain ⟨s, hs, kd, hkd, rfl⟩ := placed_step W Q hz hAB hE k he h₁ h₂
      exact ⟨s, hs, kd, hkd, Relation.EqvGen.refl _⟩

include hy in
/-- **The first placed cup gives the invariant of the segments**, from the ports of the target of the first
expression. -/
theorem segInv_first (hE : portOccs W Q (Cat.emptyAddr ws, false) = []) (hv : segs = virtSegs W (A ++ B) 0)
    (k : ℕ) :
    SegInv W Q E (.comp E (Cat.cupStepM ws A y B))
      (stepSegs segs A.length (leafCount E) (leafCount (Cat.idPorts ws A)) y k) := by
  set L := leafCount E
  set lA := leafCount (Cat.idPorts ws A)
  set I := idSegs segs A.length L lA
  have hmS : ∀ e, e ∈ leavesFrom (Cat.cupStepM ws A y B) L →
      e ∈ leavesFrom (CExpr.comp E (Cat.cupStepM ws A y B)) 0 := fun e he => by
    simp only [leavesFrom, Nat.zero_add]; exact List.mem_append_right _ he
  have hI' : ∀ s ∈ I, ∃ (i : ℕ) (hi : i < segs.length), s = I[i]'(by rw [length_idSegs]; exact hi) := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ⟨i, by rw [length_idSegs] at hi; exact hi, rfl⟩
  have hnone : ∀ s ∈ segs, s.org = none := by rw [hv]; exact virtSegs_org W _ 0
  refine ⟨runTgt_step_segs W hz hAB hy k, fun s hs => ?_, fun s hs kd hkd => ?_, fun s hs ℓ h k' ho => ?_,
    fun X hX hle => ?_, fun X hX => occAt_comp_left_seg W hX⟩
  · by_cases hsI : s ∈ I
    · refine Or.inr ⟨idSegs_rev segs _ _ _ s hsI, Or.inl (hmS _ (idSegs_leaf W hz hAB s hsI))⟩
    · exact stepSegs_leaf W hz hAB hy k s hs hsI
  · rcases stepSegs_cases W hz hAB k hs with hsI | rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := hI' s hsI
      have hsh := idSegs_getElem_shape segs A.length L lA i hi
      have hport : (I[i]'(by rw [length_idSegs]; exact hi)).port = segs[i].port := congrArg Prod.fst hsh
      have horg : (I[i]'(by rw [length_idSegs]; exact hi)).org = segs[i].org := congrArg (fun z => z.2.1) hsh
      have hpos : (I[i]'(by rw [length_idSegs]; exact hi)).pos = segs[i].pos := congrArg (fun z => z.2.2) hsh
      have hrev : (I[i]'(by rw [length_idSegs]; exact hi)).rev = false :=
        idSegs_rev segs _ _ _ _ (List.getElem_mem _)
      have hpos' : segs[i].pos = ((segs.take i).flatMap (segLetters W)).length := by
        have := virtSegs_pos W (A ++ B) 0 i (by rw [← hv]; exact hi)
        simp only [← hv, Nat.zero_add] at this; exact this
      rw [hport] at hkd
      unfold OrgLink
      rw [horg, hnone _ (List.getElem_mem hi)]
      intro X hX hp
      have hb := portOccs_bound W Q _ kd hkd
      rw [portWordAt_length] at hb
      refine Relation.EqvGen.symm _ _ (chainLinked_rel W (occAt_comp_left_seg W hX) ?_ ?_)
      · rw [hrev, hport]
        exact occAt_segBlk_id W (hmS _ (by
          have := idSegs_leaf W hz hAB (y := y) _ (List.getElem_mem (l := I) (by rw [length_idSegs]; exact hi))
          rw [hport] at this; exact this)) hkd
      · rw [hrev, hport]
        refine step_band W Q hz hAB k hi hkd X fun p hp' => ?_
        obtain ⟨b, hb'⟩ := hp p hp'
        rw [hpos, hpos'] at hb'
        exact ⟨b, hb'⟩
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.refl _
  · rcases stepSegs_cases W hz hAB k hs with hsI | rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := hI' s hsI
      have hsh := idSegs_getElem_shape segs A.length L lA i hi
      have horg : (I[i]'(by rw [length_idSegs]; exact hi)).org = segs[i].org := congrArg (fun z => z.2.1) hsh
      rw [horg, hnone _ (List.getElem_mem hi)] at ho; cases ho
    · simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, -⟩ := ho
      refine ⟨hmS _ ?_, hy⟩
      rw [leaves_step W hz hAB]
      have ey : (y.1, false) = y := Prod.ext rfl hy.symm
      simp [ey]
    · simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, -⟩ := ho
      refine ⟨hmS _ ?_, rfl⟩
      rw [leaves_step W hz hAB]
      have ey : (y.1, false) = y := Prod.ext rfl hy.symm
      simp [ey]
  · rcases occAt_comp_cases W hX with ⟨e, he, h₁, -⟩ | ⟨e, he, h₁, h₂⟩
    · have := leavesFrom_lt E 0 e he; omega
    · obtain ⟨s, hs, kd, hkd, rfl⟩ := placed_step W Q hz hAB hE k he h₁ h₂
      exact ⟨s, hs, kd, hkd, Relation.EqvGen.refl _⟩

end Step

end ChainInv

end SymPlGH.Paper.Section14Record
