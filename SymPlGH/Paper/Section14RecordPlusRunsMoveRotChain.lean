module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotExpr
public import SymPlGH.Paper.Section14RecordPlusRunsChain
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts

/-!
# The chains of occurrences through a rotated content

The boundaries of the cup and of the cap of a string of ports, and of the identities on ports, are read port by port
(`PRun`: a leaf, the port read there, and whether the letters of the leaf are read backwards, as the second half of a
cup or the first half of a cap reads them). An occurrence of a node in the port read by a run stands at the leaf of the
run (`runBlock`), and two runs at the same places of a composite that read the same port carry the same occurrences
one step of a chain apart (`stepO_of_runs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Occurrences and steps of an expression whose leaves are numbered from `o` -/

/-- An occurrence of `Q` in the expression `c` whose leaves are numbered from `o`. -/
def OccAtO (c : CExpr P.R.signature) (o Q : ℕ) (B : OccBlock) : Prop :=
  ∃ e ∈ leavesFrom c o, e.1 = B.leaf ∧ ∃ bp ∈ leafPorts (Cat.plusProgram ws) e.2, bp.1 = B.port ∧
    (B.off, B.rev) ∈ portOccs (Cat.plusProgram ws) Q bp.2

/-- A band of `Q` at a composite of the expression `c` whose leaves are numbered from `o`. -/
def StepO (c : CExpr P.R.signature) (o Q : ℕ) (B B' : OccBlock) : Prop :=
  ∃ T Sr, (T, Sr) ∈ compPairs (Cat.plusProgram ws) c o ∧ ∀ p < ((Cat.plusProgram ws).word Q).length,
    ∃ k : ℕ, T[k]? = some (blockLetter (Cat.plusProgram ws) Q B p) ∧
      Sr[k]? = some (blockLetter (Cat.plusProgram ws) Q B' p)

/-- Two occurrences of `Q` joined by bands in the expression `c` whose leaves are numbered from `o`. -/
def ChainO (c : CExpr P.R.signature) (o Q : ℕ) : OccBlock → OccBlock → Prop :=
  Relation.EqvGen fun B B' => OccAtO Cat ws c o Q B ∧ OccAtO Cat ws c o Q B' ∧ StepO Cat ws c o Q B B'

section Lift

variable {Cat ws}

theorem OccAtO.comp_left {f g : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock} (h : OccAtO Cat ws f o Q B) :
    OccAtO Cat ws (.comp f g) o Q B := by
  obtain ⟨e, he, h1⟩ := h
  exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact Or.inl he, h1⟩

theorem OccAtO.comp_right {f g : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock}
    (h : OccAtO Cat ws g (o + leafCount f) Q B) : OccAtO Cat ws (.comp f g) o Q B := by
  obtain ⟨e, he, h1⟩ := h
  exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact Or.inr he, h1⟩

theorem OccAtO.tensor_left {f g : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock} (h : OccAtO Cat ws f o Q B) :
    OccAtO Cat ws (.tensor f g) o Q B := by
  obtain ⟨e, he, h1⟩ := h
  exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact Or.inl he, h1⟩

theorem OccAtO.tensor_right {f g : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock}
    (h : OccAtO Cat ws g (o + leafCount f) Q B) : OccAtO Cat ws (.tensor f g) o Q B := by
  obtain ⟨e, he, h1⟩ := h
  exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact Or.inr he, h1⟩

theorem StepO.comp_left {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : StepO Cat ws f o Q B B') :
    StepO Cat ws (.comp f g) o Q B B' := by
  obtain ⟨T, Sr, hm, h1⟩ := h
  exact ⟨T, Sr, by simp only [compPairs, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hm), h1⟩

theorem StepO.comp_right {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock}
    (h : StepO Cat ws g (o + leafCount f) Q B B') : StepO Cat ws (.comp f g) o Q B B' := by
  obtain ⟨T, Sr, hm, h1⟩ := h
  exact ⟨T, Sr, by simp only [compPairs, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hm), h1⟩

theorem StepO.tensor_left {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : StepO Cat ws f o Q B B') :
    StepO Cat ws (.tensor f g) o Q B B' := by
  obtain ⟨T, Sr, hm, h1⟩ := h
  exact ⟨T, Sr, by simp only [compPairs, List.mem_append]; exact Or.inl hm, h1⟩

theorem StepO.tensor_right {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock}
    (h : StepO Cat ws g (o + leafCount f) Q B B') : StepO Cat ws (.tensor f g) o Q B B' := by
  obtain ⟨T, Sr, hm, h1⟩ := h
  exact ⟨T, Sr, by simp only [compPairs, List.mem_append]; exact Or.inr hm, h1⟩

theorem ChainO.mono {c d : CExpr P.R.signature} {o o' Q : ℕ}
    (hO : ∀ B, OccAtO Cat ws c o Q B → OccAtO Cat ws d o' Q B)
    (hS : ∀ B B', StepO Cat ws c o Q B B' → StepO Cat ws d o' Q B B') {B B' : OccBlock}
    (h : ChainO Cat ws c o Q B B') : ChainO Cat ws d o' Q B B' := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨hO a hab.1, hO b hab.2.1, hS a b hab.2.2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem ChainO.comp_left {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws f o Q B B') :
    ChainO Cat ws (.comp f g) o Q B B' :=
  h.mono (fun _ h => h.comp_left) (fun _ _ h => h.comp_left)

theorem ChainO.comp_right {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock}
    (h : ChainO Cat ws g (o + leafCount f) Q B B') : ChainO Cat ws (.comp f g) o Q B B' :=
  h.mono (fun _ h => h.comp_right) (fun _ _ h => h.comp_right)

theorem ChainO.tensor_left {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws f o Q B B') :
    ChainO Cat ws (.tensor f g) o Q B B' :=
  h.mono (fun _ h => h.tensor_left) (fun _ _ h => h.tensor_left)

theorem ChainO.tensor_right {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock}
    (h : ChainO Cat ws g (o + leafCount f) Q B B') : ChainO Cat ws (.tensor f g) o Q B B' :=
  h.mono (fun _ h => h.tensor_right) (fun _ _ h => h.tensor_right)

/-- At the first leaf `0`, bands are chains of the expression. -/
theorem ChainO.chainLinked {c : CExpr P.R.signature} {Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws c 0 Q B B') :
    ChainLinked (Cat.plusProgram ws) c Q B B' := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨hab.1, hab.2.1, Or.inr hab.2.2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Lift

/-! ## Runs of letters reading a port -/

/-- **A run of letters reading a port**: the leaf, the port read, and `true` when the letters of the leaf are read
backwards (the leaf then carries the dual port). -/
abbrev PRun := ℕ × (ℕ × Bool) × Bool

/-- The dual of a port. -/
def dualP (w : ℕ × Bool) : ℕ × Bool := (w.1, !w.2)

/-- The letters of a run, in order. -/
def PlusCatalogue.runLetters (R : PRun) : List (ℕ × ℕ) :=
  if R.2.2 then (lts R.1 (Cat.plen ws R.2.1)).reverse else lts R.1 (Cat.plen ws R.2.1)

/-- The letters of a list of runs, in order. -/
def PlusCatalogue.runsLetters (Rs : List PRun) : List (ℕ × ℕ) := Rs.flatMap (Cat.runLetters ws)

/-- The length of the string of a node of the program of the expansion. -/
abbrev PlusCatalogue.qLen (Q : ℕ) : ℕ := ((Cat.plusProgram ws).word Q).length

/-- **The occurrence at the leaf of a run** of the occurrence `kd` of `Q` in the port the run reads. -/
def PlusCatalogue.runBlock (Q : ℕ) (R : PRun) (kd : ℕ × Bool) : OccBlock :=
  if R.2.2 then ⟨R.1, 0, Cat.plen ws R.2.1 - kd.1 - Cat.qLen ws Q, !kd.2⟩ else ⟨R.1, 0, kd.1, kd.2⟩

/-- The place in the port of the letter `p` of the occurrence `kd` of `Q`. -/
def PlusCatalogue.occPos (Q : ℕ) (kd : ℕ × Bool) (p : ℕ) : ℕ :=
  if kd.2 then kd.1 + Cat.qLen ws Q - 1 - p else kd.1 + p

theorem plen_eq (w : ℕ × Bool) : Cat.plen ws w = ((Cat.plusProgram ws).word w.1).length := by
  unfold PlusCatalogue.plen; exact portWordAt_length _ w

theorem occ_le {Q : ℕ} {w : ℕ × Bool} {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) Q w) :
    kd.1 + Cat.qLen ws Q ≤ Cat.plen ws w :=
  portOccs_le_length _ Q w kd h

theorem portOccs_true_map (Q a : ℕ) :
    portOccs (Cat.plusProgram ws) Q (a, true) = (portOccs (Cat.plusProgram ws) Q (a, false)).map
      fun kd => (((Cat.plusProgram ws).word a).length - kd.1 - Cat.qLen ws Q, !kd.2) := by
  unfold portOccs; simp [List.map_map, Function.comp]

/-- **An occurrence in a dual port**, read from the other end. -/
theorem portOccs_dualP {Q : ℕ} {w : ℕ × Bool} {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) Q w) :
    (Cat.plen ws w - kd.1 - Cat.qLen ws Q, !kd.2) ∈ portOccs (Cat.plusProgram ws) Q (dualP w) := by
  have hle := occ_le Cat ws h
  obtain ⟨a, b⟩ := w
  rw [plen_eq] at hle ⊢
  simp only [dualP] at hle ⊢
  cases b with
  | false =>
      rw [Bool.not_false, portOccs_true_map, List.mem_map]
      exact ⟨kd, h, rfl⟩
  | true =>
      rw [Bool.not_true]
      rw [portOccs_true_map, List.mem_map] at h
      obtain ⟨kd₀, h₀, rfl⟩ := h
      have hle₀ := portOccs_le_length _ Q _ _ h₀
      rw [portWordAt_length] at hle₀
      simp only at hle₀ ⊢
      convert h₀ using 1
      ext
      · simp only [PlusCatalogue.qLen] at *; omega
      · simp

/-- **The letter `p` of the occurrence at the leaf of a run stands at its place in the letters of the run.** -/
theorem runBlock_letter (Q : ℕ) (R : PRun) {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1)
    {p : ℕ} (hp : p < Cat.qLen ws Q) :
    (Cat.runLetters ws R)[Cat.occPos ws Q kd p]? = some (blockLetter (Cat.plusProgram ws) Q (Cat.runBlock ws Q R kd) p) := by
  have hle := occ_le Cat ws h
  obtain ⟨l, w, bw⟩ := R
  obtain ⟨k, rv⟩ := kd
  simp only at hle h ⊢
  unfold PlusCatalogue.runLetters PlusCatalogue.runBlock PlusCatalogue.occPos blockLetter
  simp only [PlusCatalogue.qLen] at hle hp ⊢
  cases bw <;> cases rv <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
  · rw [lts_getElem?, ite_t (by omega)]; simp
  · rw [lts_getElem?, ite_t (by omega)]; simp
  · rw [lts_rev_getElem?, ite_t (by omega)]; congr 2; omega
  · rw [lts_rev_getElem?, ite_t (by omega)]; congr 2; omega

theorem runOccPos_lt (Q : ℕ) {w : ℕ × Bool} {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) Q w) {p : ℕ}
    (hp : p < Cat.qLen ws Q) : Cat.occPos ws Q kd p < Cat.plen ws w := by
  have := occ_le Cat ws h
  unfold PlusCatalogue.occPos; split <;> omega

theorem length_runLetters (R : PRun) : (Cat.runLetters ws R).length = Cat.plen ws R.2.1 := by
  unfold PlusCatalogue.runLetters; split <;> simp [length_lts]

theorem length_runsLetters_take (RA RB : List PRun) (h : RA.map (·.2.1) = RB.map (·.2.1)) (i : ℕ) :
    (Cat.runsLetters ws (RA.take i)).length = (Cat.runsLetters ws (RB.take i)).length := by
  unfold PlusCatalogue.runsLetters
  simp only [List.length_flatMap, length_runLetters]
  have : (RA.take i).map (fun R : PRun => Cat.plen ws R.2.1) = (RB.take i).map (fun R : PRun => Cat.plen ws R.2.1) := by
    have h' := congrArg (fun l => (l.take i).map (Cat.plen ws)) h
    simpa [List.map_take, List.map_map, Function.comp_def] using h'
  rw [this]

theorem runsLetters_split (Rs : List PRun) (i : ℕ) (hi : i < Rs.length) :
    Cat.runsLetters ws Rs = Cat.runsLetters ws (Rs.take i) ++ (Cat.runLetters ws Rs[i] ++
      Cat.runsLetters ws (Rs.drop (i + 1))) := by
  unfold PlusCatalogue.runsLetters
  have e : Rs = Rs.take i ++ Rs[i] :: Rs.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  conv_lhs => rw [e]
  rw [List.flatMap_append, List.flatMap_cons]

/-- **Two runs at the same places of a composite reading the same port carry the same occurrences, one band apart.** -/
theorem stepO_of_runs {c : CExpr P.R.signature} {o Q : ℕ} {RA RB : List PRun}
    (hc : (Cat.runsLetters ws RA, Cat.runsLetters ws RB) ∈ compPairs (Cat.plusProgram ws) c o)
    (hp : RA.map (·.2.1) = RB.map (·.2.1)) {i : ℕ} (hi : i < RA.length) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q (RA[i]).2.1) :
    StepO Cat ws c o Q (Cat.runBlock ws Q RA[i] kd)
      (Cat.runBlock ws Q (RB[i]'(by have := congrArg List.length hp; simp at this; omega)) kd) := by
  have hl : RB.length = RA.length := by have := congrArg List.length hp; simp at this; omega
  have hi' : i < RB.length := by omega
  have hport : (RB[i]).2.1 = (RA[i]).2.1 := by
    have := congrArg (fun l => l[i]?) hp
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some,
      Option.some.injEq] at this
    exact this.symm
  refine ⟨_, _, hc, fun p hp' => ⟨(Cat.runsLetters ws (RA.take i)).length + Cat.occPos ws Q kd p, ?_, ?_⟩⟩
  · rw [runsLetters_split Cat ws RA i hi, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_runLetters]; exact runOccPos_lt Cat ws Q hk hp')]
    exact runBlock_letter Cat ws Q _ hk hp'
  · rw [runsLetters_split Cat ws RB i hi', length_runsLetters_take Cat ws RA RB hp i,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_runLetters, hport]; exact runOccPos_lt Cat ws Q hk hp')]
    exact runBlock_letter Cat ws Q _ (by rw [hport]; exact hk) hp'

/-! ## The runs of identities, cups and caps on ports -/

/-- The runs of the identities on the ports `ps`, from the leaf `o`. -/
def idRuns : List (ℕ × Bool) → ℕ → List PRun
  | [], _ => []
  | [p], o => [(o, p, false)]
  | p :: q :: ps, o => (o, p, false) :: idRuns (q :: ps) (o + 1)

theorem idRuns_ports : ∀ (ps : List (ℕ × Bool)) (o : ℕ), (idRuns ps o).map (·.2.1) = ps
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: ps, o => by simp only [idRuns, List.map_cons]; rw [idRuns_ports (q :: ps)]

theorem length_idRuns (ps : List (ℕ × Bool)) (o : ℕ) : (idRuns ps o).length = ps.length := by
  have := congrArg List.length (idRuns_ports ps o); simpa using this

theorem tgtL_idPorts_runs : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o = Cat.runsLetters ws (idRuns ps o)
  | [], o => by
      simp [PlusCatalogue.idPorts, idRuns, PlusCatalogue.runsLetters, tgtL, runTgt, lettersAt, portWordAt,
        Cat.word_emptyAddr ws]
  | [p], o => by
      simp only [PlusCatalogue.idPorts, idRuns, PlusCatalogue.runsLetters, tgtL, runTgt, lettersAt_fst_lts,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, PlusCatalogue.runLetters, Bool.false_eq_true,
        ↓reduceIte]; rfl
  | p :: q :: ps, o => by
      have ih := tgtL_idPorts_runs (q :: ps) (o + 1)
      simp only [PlusCatalogue.idPorts] at ih ⊢
      rw [tgtL_tensor, show leafCount (CExpr.identity (S := P.R.signature) p) = 1 from rfl, ih]
      simp only [idRuns, PlusCatalogue.runsLetters, List.flatMap_cons, PlusCatalogue.runLetters, Bool.false_eq_true,
        ↓reduceIte, tgtL, runTgt, lettersAt_fst_lts, leafCount]; rfl

theorem leaves_idPorts_mem : ∀ (ps : List (ℕ × Bool)) (o : ℕ) (i : ℕ) (hi : i < (idRuns ps o).length),
    ((idRuns ps o)[i].1, CExpr.identity (S := P.R.signature) (idRuns ps o)[i].2.1) ∈
      leavesFrom (Cat.idPorts ws ps) o ∧ (idRuns ps o)[i].2.2 = false
  | [], _, i, hi => by simp [idRuns] at hi
  | [p], o, i, hi => by
      simp only [idRuns, List.length_cons, List.length_nil] at hi
      obtain rfl : i = 0 := by omega
      simp [idRuns, PlusCatalogue.idPorts, leavesFrom]
  | p :: q :: ps, o, i, hi => by
      cases i with
      | zero => simp [idRuns, PlusCatalogue.idPorts, leavesFrom]
      | succ i =>
          simp only [idRuns, List.length_cons] at hi
          have ih := leaves_idPorts_mem (q :: ps) (o + 1) i (by omega)
          simp only [idRuns, List.getElem_cons_succ, PlusCatalogue.idPorts, leavesFrom, List.mem_append,
            leafCount] at ih ⊢
          exact ⟨Or.inr ih.1, ih.2⟩

/-- **The occurrence at the leaf of a run of identities.** -/
theorem occAtO_idRuns (ps : List (ℕ × Bool)) (o Q : ℕ) (i : ℕ) (hi : i < (idRuns ps o).length) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q (idRuns ps o)[i].2.1) :
    OccAtO Cat ws (Cat.idPorts ws ps) o Q (Cat.runBlock ws Q (idRuns ps o)[i] kd) := by
  obtain ⟨hm, hb⟩ := leaves_idPorts_mem Cat ws ps o i hi
  refine ⟨_, hm, ?_, (0, (idRuns ps o)[i].2.1), by simp [leafPorts], ?_, ?_⟩
  · simp [PlusCatalogue.runBlock, hb]
  · simp [PlusCatalogue.runBlock, hb]
  · simp only [PlusCatalogue.runBlock, hb, Bool.false_eq_true, ↓reduceIte]; exact hk

theorem dualP_dualP (w : ℕ × Bool) : dualP (dualP w) = w := by simp [dualP]

theorem plen_dualP (w : ℕ × Bool) : Cat.plen ws (dualP w) = Cat.plen ws w := plen_dual Cat ws w

/-- **The occurrence at the leaf of a run**, when the leaf carries the port of the run (its dual for a run read
backwards). -/
theorem occAtO_run {c : CExpr P.R.signature} {o Q : ℕ} {R : PRun} {d : CExpr P.R.signature}
    (hm : (R.1, d) ∈ leavesFrom c o) (hp : leafPorts (Cat.plusProgram ws) d = [(0, if R.2.2 then dualP R.2.1 else R.2.1)])
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) :
    OccAtO Cat ws c o Q (Cat.runBlock ws Q R kd) := by
  refine ⟨_, hm, ?_, (0, if R.2.2 then dualP R.2.1 else R.2.1), by rw [hp]; simp, ?_, ?_⟩
  · unfold PlusCatalogue.runBlock; split <;> rfl
  · unfold PlusCatalogue.runBlock; split <;> rfl
  · unfold PlusCatalogue.runBlock
    split
    · rename_i hb
      simp only [hb, ↓reduceIte]
      have := portOccs_dualP Cat ws hk
      exact this
    · rename_i hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact hk

/-- The occurrence `kd` of `Q` in a port read from its other end, in the dual port. -/
def PlusCatalogue.flipK (Q : ℕ) (w : ℕ × Bool) (kd : ℕ × Bool) : ℕ × Bool :=
  (Cat.plen ws w - kd.1 - Cat.qLen ws Q, !kd.2)

theorem flipK_mem {Q : ℕ} {w : ℕ × Bool} {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) Q w) :
    Cat.flipK ws Q w kd ∈ portOccs (Cat.plusProgram ws) Q (dualP w) := portOccs_dualP Cat ws h

theorem flipK_flipK {Q : ℕ} {w : ℕ × Bool} {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) Q w) :
    Cat.flipK ws Q (dualP w) (Cat.flipK ws Q w kd) = kd := by
  have := occ_le Cat ws h
  unfold PlusCatalogue.flipK
  rw [plen_dualP]
  ext
  · simp only; omega
  · simp

/-- The occurrence at the leaf of a run read backwards is that at the same leaf read forwards, from the other end. -/
theorem runBlock_bwd (Q l : ℕ) (w : ℕ × Bool) {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) Q w) :
    Cat.runBlock ws Q (l, dualP w, true) (Cat.flipK ws Q w kd) = Cat.runBlock ws Q (l, w, false) kd := by
  have := occ_le Cat ws h
  simp only [PlusCatalogue.runBlock, PlusCatalogue.flipK, ↓reduceIte, Bool.false_eq_true, plen_dualP, Bool.not_not]
  congr 1
  omega

/-- **The runs of the target of the cup of the ports `ps`**, from the leaf `o`: the ports, then their duals. -/
def PlusCatalogue.cupRuns : List (ℕ × Bool) → ℕ → List PRun
  | [], _ => []
  | [p], o => [(o, p, false), (o, dualP p, true)]
  | p :: q :: ps, o => (o + 1, p, false) :: (PlusCatalogue.cupRuns (q :: ps) (o + 2) ++
      [(o + 2 + leafCount (Cat.cupPorts ws (q :: ps)), dualP p, false)])

theorem length_cupRuns : ∀ (ps : List (ℕ × Bool)) (o : ℕ), (Cat.cupRuns ws ps o).length = 2 * ps.length
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: ps, o => by
      simp only [PlusCatalogue.cupRuns, List.length_cons, List.length_append, List.length_nil,
        length_cupRuns (q :: ps)]
      omega

theorem tgtL_cupPorts_runs : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    tgtL (Cat.plusProgram ws) (Cat.cupPorts ws ps) o = Cat.runsLetters ws (Cat.cupRuns ws ps o)
  | [], o => by
      simp [PlusCatalogue.cupPorts, PlusCatalogue.cupRuns, PlusCatalogue.runsLetters, tgtL, runTgt, lettersAt,
        portWordAt, Cat.word_emptyAddr ws]
  | [p], o => by
      rw [tgtL_cupPorts_one]
      simp only [PlusCatalogue.cupRuns, PlusCatalogue.runsLetters, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP]
  | p :: q :: ps, o => by
      rw [tgtL_cupPorts_cons, tgtL_cupPorts_runs (q :: ps)]
      simp only [PlusCatalogue.cupRuns, PlusCatalogue.runsLetters, List.flatMap_cons, List.flatMap_append,
        List.flatMap_nil, List.append_nil, PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP]

/-- **The runs of the target of a cup read the ports, then their duals in the reverse order.** -/
theorem cupRuns_ports : ∀ (ps : List (ℕ × Bool)) (o : ℕ), (Cat.cupRuns ws ps o).map (·.2.1) = ps ++ dualPorts ps
  | [], _ => rfl
  | [p], _ => rfl
  | p :: q :: ps, o => by
      simp only [PlusCatalogue.cupRuns, List.map_cons, List.map_append, cupRuns_ports (q :: ps), List.map_nil]
      simp [dualPorts, dualP, List.map_append]

theorem dualPorts_getElem? (ps : List (ℕ × Bool)) (j : ℕ) (hj : j < ps.length) :
    (ps ++ dualPorts ps)[2 * ps.length - 1 - j]? = some (dualP ps[j]) := by
  rw [List.getElem?_append_right (by omega)]
  simp only [dualPorts, List.getElem?_map, List.getElem?_reverse (by omega : ps.length - 1 - j < ps.length)]
  rw [show 2 * ps.length - 1 - j - ps.length = ps.length - 1 - j by omega,
    List.getElem?_reverse (by omega : ps.length - 1 - j < ps.length)]
  rw [show ps.length - 1 - (ps.length - 1 - j) = j by omega, List.getElem?_eq_getElem hj]
  rfl

theorem leafPorts_identity (w : ℕ × Bool) :
    leafPorts (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) w) = [(0, w)] := rfl

theorem leafPorts_cup (w : ℕ × Bool) : leafPorts (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) w) = [(0, w)] := rfl

theorem leafPorts_cap (w : ℕ × Bool) : leafPorts (Cat.plusProgram ws) (CExpr.cap (S := P.R.signature) w) = [(0, w)] := rfl

/-- **The occurrences at mirror runs of the target of a cup are joined by bands.** -/
theorem cupPorts_chain (Q : ℕ) : ∀ (ps : List (ℕ × Bool)) (o j : ℕ) (R R' : PRun) (kd : ℕ × Bool),
    (Cat.cupRuns ws ps o)[j]? = some R → (Cat.cupRuns ws ps o)[2 * ps.length - 1 - j]? = some R' → j < ps.length →
    kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1 →
    ChainO Cat ws (Cat.cupPorts ws ps) o Q (Cat.runBlock ws Q R kd) (Cat.runBlock ws Q R' (Cat.flipK ws Q R.2.1 kd))
  | [], _, j, _, _, _, _, _, hj, _ => by simp at hj
  | [p], o, j, R, R', kd, hR, hR', hj, hk => by
      simp only [List.length_cons, List.length_nil] at hj
      obtain rfl : j = 0 := by omega
      simp only [PlusCatalogue.cupRuns, List.getElem?_cons_zero, Option.some.injEq, List.length_cons,
        List.length_nil] at hR hR'
      simp only [show 2 * (0 + 1) - 1 - 0 = 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hR'
      subst hR hR'
      rw [runBlock_bwd Cat ws Q o p hk]
      exact Relation.EqvGen.refl _
  | p :: q :: ps, o, j, R, R', kd, hR, hR', hj, hk => by
      set lc := leafCount (Cat.cupPorts ws (q :: ps))
      have hl := length_cupRuns Cat ws (q :: ps) (o + 2)
      simp only [List.length_cons] at hl hj hR'
      cases j with
      | zero =>
          simp only [PlusCatalogue.cupRuns, List.getElem?_cons_zero, Option.some.injEq] at hR
          rw [show 2 * (ps.length + 1 + 1) - 1 - 0 = (2 * (ps.length + 1)) + 1 by omega] at hR'
          simp only [PlusCatalogue.cupRuns, List.getElem?_cons_succ] at hR'
          rw [List.getElem?_append_right (by rw [hl]), hl, Nat.sub_self] at hR'
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hR'
          subst hR hR'
          simp only at hk ⊢
          -- the joint of the cup and the identities
          have hc : (Cat.runsLetters ws [(o, p, false), (o, dualP p, true)],
              Cat.runsLetters ws [(o + 1, p, false), (o + 2 + lc, dualP p, false)]) ∈
              compPairs (Cat.plusProgram ws) (Cat.cupPorts ws (p :: q :: ps)) o := by
            have e1 : Cat.runsLetters ws [(o, p, false), (o, dualP p, true)] =
                tgtL (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) p) o := by
              simp only [PlusCatalogue.runsLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP, tgtL, runTgt, List.map_append,
                List.map_reverse, lettersAt_fst_lts]; rfl
            have e2 : Cat.runsLetters ws [(o + 1, p, false), (o + 2 + lc, dualP p, false)] =
                srcLs (Cat.plusProgram ws) (.tensor (.identity p) (.tensor (Cat.cupPorts ws (q :: ps))
                  (.identity (p.1, !p.2)))) (o + leafCount (CExpr.cup (S := P.R.signature) p)) := by
              simp only [PlusCatalogue.runsLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP, srcLs, runSrc, List.map_append,
                lettersAt_fst_lts, runSrc_cupPorts, List.nil_append, leafCount]
              rw [show (portWordAt (Cat.plusProgram ws) (p.1, !p.2)).length = Cat.plen ws p from plen_dual Cat ws p]
              rfl
            rw [e1, e2]
            simp only [PlusCatalogue.cupPorts, compPairs, List.mem_cons]
            exact Or.inl rfl
          have hports : [(o, p, false), (o, dualP p, true)].map (fun R : PRun => R.2.1) =
              [(o + 1, p, false), (o + 2 + lc, dualP p, false)].map (fun R : PRun => R.2.1) := rfl
          have s0 := stepO_of_runs Cat ws hc hports (i := 0) (by simp) hk
          have hk' := flipK_mem Cat ws hk
          have s1 := stepO_of_runs Cat ws hc hports (i := 1) (by simp) hk'
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at s0 s1
          rw [runBlock_bwd Cat ws Q o p hk] at s1
          have occCup : OccAtO Cat ws (Cat.cupPorts ws (p :: q :: ps)) o Q (Cat.runBlock ws Q (o, p, false) kd) :=
            occAtO_run Cat ws (R := (o, p, false)) (d := CExpr.cup p)
              (by simp [PlusCatalogue.cupPorts, leavesFrom]) (by simp [leafPorts_cup]) hk
          have occA : OccAtO Cat ws (Cat.cupPorts ws (p :: q :: ps)) o Q (Cat.runBlock ws Q (o + 1, p, false) kd) :=
            occAtO_run Cat ws (R := (o + 1, p, false)) (d := CExpr.identity p)
              (by simp [PlusCatalogue.cupPorts, leavesFrom, leafCount]) (by simp [leafPorts_identity]) hk
          have occZ : OccAtO Cat ws (Cat.cupPorts ws (p :: q :: ps)) o Q
              (Cat.runBlock ws Q (o + 2 + lc, dualP p, false) (Cat.flipK ws Q p kd)) :=
            occAtO_run Cat ws (R := (o + 2 + lc, dualP p, false)) (d := CExpr.identity (p.1, !p.2))
              (by simp [PlusCatalogue.cupPorts, leavesFrom, leafCount, lc])
              (by simp [leafPorts_identity, dualP]) hk'
          exact (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨occCup, occA, s0⟩)).trans _ _ _
            (Relation.EqvGen.rel _ _ ⟨occCup, occZ, s1⟩) |>.symm |>.symm
      | succ j =>
          simp only [PlusCatalogue.cupRuns, List.getElem?_cons_succ] at hR
          rw [List.getElem?_append_left (by rw [hl]; omega)] at hR
          rw [show 2 * (ps.length + 1 + 1) - 1 - (j + 1) = (2 * (ps.length + 1) - 1 - j) + 1 by omega] at hR'
          simp only [PlusCatalogue.cupRuns, List.getElem?_cons_succ] at hR'
          rw [List.getElem?_append_left (by rw [hl]; omega)] at hR'
          have ih := cupPorts_chain Q (q :: ps) (o + 2) j R R' kd hR (by simpa using hR') (by simp; omega) hk
          exact ChainO.comp_right (ChainO.tensor_right (ChainO.tensor_left ih))

/-- A leaf of an expression carrying the port of a run (its dual for a run read backwards). -/
def RunLeaf (c : CExpr P.R.signature) (o : ℕ) (R : PRun) : Prop :=
  ∃ d, (R.1, d) ∈ leavesFrom c o ∧ leafPorts (Cat.plusProgram ws) d = [(0, if R.2.2 then dualP R.2.1 else R.2.1)]

theorem RunLeaf.occ {c : CExpr P.R.signature} {o Q : ℕ} {R : PRun} (h : RunLeaf Cat ws c o R) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) : OccAtO Cat ws c o Q (Cat.runBlock ws Q R kd) := by
  obtain ⟨d, hm, hp⟩ := h
  exact occAtO_run Cat ws hm hp hk

section LeafLift

variable {Cat ws}

theorem RunLeaf.comp_left {f g : CExpr P.R.signature} {o : ℕ} {R : PRun} (h : RunLeaf Cat ws f o R) :
    RunLeaf Cat ws (.comp f g) o R := by
  obtain ⟨d, hm, hp⟩ := h; exact ⟨d, by simp only [leavesFrom, List.mem_append]; exact Or.inl hm, hp⟩

theorem RunLeaf.comp_right {f g : CExpr P.R.signature} {o : ℕ} {R : PRun} (h : RunLeaf Cat ws g (o + leafCount f) R) :
    RunLeaf Cat ws (.comp f g) o R := by
  obtain ⟨d, hm, hp⟩ := h; exact ⟨d, by simp only [leavesFrom, List.mem_append]; exact Or.inr hm, hp⟩

theorem RunLeaf.tensor_left {f g : CExpr P.R.signature} {o : ℕ} {R : PRun} (h : RunLeaf Cat ws f o R) :
    RunLeaf Cat ws (.tensor f g) o R := by
  obtain ⟨d, hm, hp⟩ := h; exact ⟨d, by simp only [leavesFrom, List.mem_append]; exact Or.inl hm, hp⟩

theorem RunLeaf.tensor_right {f g : CExpr P.R.signature} {o : ℕ} {R : PRun}
    (h : RunLeaf Cat ws g (o + leafCount f) R) : RunLeaf Cat ws (.tensor f g) o R := by
  obtain ⟨d, hm, hp⟩ := h; exact ⟨d, by simp only [leavesFrom, List.mem_append]; exact Or.inr hm, hp⟩

end LeafLift

theorem runLeaf_idRuns (ps : List (ℕ × Bool)) (o : ℕ) {R : PRun} (h : R ∈ idRuns ps o) :
    RunLeaf Cat ws (Cat.idPorts ws ps) o R := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  obtain ⟨hm, hb⟩ := leaves_idPorts_mem Cat ws ps o i hi
  exact ⟨_, hm, by rw [hb]; rfl⟩

theorem runLeaf_cupRuns : ∀ (ps : List (ℕ × Bool)) (o : ℕ) {R : PRun}, R ∈ Cat.cupRuns ws ps o →
    RunLeaf Cat ws (Cat.cupPorts ws ps) o R
  | [], _, R, h => by simp [PlusCatalogue.cupRuns] at h
  | [p], o, R, h => by
      simp only [PlusCatalogue.cupRuns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨CExpr.cup p, by simp [PlusCatalogue.cupPorts, leavesFrom], rfl⟩
      · exact ⟨CExpr.cup p, by simp [PlusCatalogue.cupPorts, leavesFrom], by simp [leafPorts_cup, dualP_dualP]⟩
  | p :: q :: ps, o, R, h => by
      simp only [PlusCatalogue.cupRuns, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
      rcases h with rfl | h | rfl
      · exact ⟨CExpr.identity p, by simp [PlusCatalogue.cupPorts, leavesFrom, leafCount], rfl⟩
      · exact RunLeaf.comp_right (RunLeaf.tensor_right (RunLeaf.tensor_left (runLeaf_cupRuns (q :: ps) (o + 2) h)))
      · exact ⟨CExpr.identity (p.1, !p.2), by simp [PlusCatalogue.cupPorts, leavesFrom, leafCount], rfl⟩

/-- **The runs of the source of the cap of the ports `ps`**, from the leaf `o`: the duals of the ports in the reverse
order, then the ports. -/
def PlusCatalogue.capRuns : List (ℕ × Bool) → ℕ → List PRun
  | [], _ => []
  | [p], o => [(o, dualP p, true), (o, p, false)]
  | p :: q :: ps, o => idRuns (dualPorts (q :: ps)) o ++
      ([(o + leafCount (Cat.idPorts ws (dualPorts (q :: ps))), dualP p, true),
        (o + leafCount (Cat.idPorts ws (dualPorts (q :: ps))), p, false)] ++
        idRuns (q :: ps) (o + leafCount (Cat.idPorts ws (dualPorts (q :: ps))) + 1))

theorem capRuns_ports : ∀ (ps : List (ℕ × Bool)) (o : ℕ), (Cat.capRuns ws ps o).map (·.2.1) = dualPorts ps ++ ps
  | [], _ => rfl
  | [p], _ => rfl
  | p :: q :: ps, o => by
      simp only [PlusCatalogue.capRuns, List.map_append, idRuns_ports, List.map_cons, List.map_nil]
      simp [dualPorts, dualP, List.map_append]

theorem length_capRuns (ps : List (ℕ × Bool)) (o : ℕ) : (Cat.capRuns ws ps o).length = 2 * ps.length := by
  have := congrArg List.length (capRuns_ports Cat ws ps o)
  simp [dualPorts] at this; omega

theorem srcLs_capPorts_runs : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    srcLs (Cat.plusProgram ws) (Cat.capPorts ws ps) o = Cat.runsLetters ws (Cat.capRuns ws ps o)
  | [], o => by
      simp [PlusCatalogue.capPorts, PlusCatalogue.capRuns, PlusCatalogue.runsLetters, srcLs, runSrc, lettersAt,
        portWordAt, Cat.word_emptyAddr ws]
  | [p], o => by
      rw [srcLs_capPorts_one]
      simp only [PlusCatalogue.capRuns, PlusCatalogue.runsLetters, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP]
  | p :: q :: ps, o => by
      rw [srcLs_capPorts_cons, tgtL_idPorts_runs, tgtL_idPorts_runs]
      simp only [PlusCatalogue.capRuns, PlusCatalogue.runsLetters, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP,
        List.append_assoc]

theorem runLeaf_capRuns : ∀ (ps : List (ℕ × Bool)) (o : ℕ) {R : PRun}, R ∈ Cat.capRuns ws ps o →
    RunLeaf Cat ws (Cat.capPorts ws ps) o R
  | [], _, R, h => by simp [PlusCatalogue.capRuns] at h
  | [p], o, R, h => by
      simp only [PlusCatalogue.capRuns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨CExpr.cap p, by simp [PlusCatalogue.capPorts, leavesFrom], by simp [leafPorts_cap, dualP_dualP]⟩
      · exact ⟨CExpr.cap p, by simp [PlusCatalogue.capPorts, leavesFrom], rfl⟩
  | p :: q :: ps, o, R, h => by
      simp only [PlusCatalogue.capRuns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | (rfl | rfl) | h
      · exact RunLeaf.comp_left (RunLeaf.tensor_left (runLeaf_idRuns Cat ws _ _ h))
      · exact RunLeaf.comp_left (RunLeaf.tensor_right
          ⟨CExpr.cap p, by simp [leavesFrom], by simp [leafPorts_cap, dualP_dualP]⟩)
      · exact RunLeaf.comp_left (RunLeaf.tensor_right ⟨CExpr.cap p, by simp [leavesFrom], rfl⟩)
      · exact RunLeaf.comp_left (RunLeaf.tensor_right (RunLeaf.tensor_right (runLeaf_idRuns Cat ws _ _ h)))

theorem runs_port {l : List PRun} {ps : List (ℕ × Bool)} (hl : l.map (·.2.1) = ps) {j : ℕ} {R : PRun}
    (h : l[j]? = some R) : ps[j]? = some R.2.1 := by
  rw [← hl, List.getElem?_map, h]; rfl

/-- `stepO_of_runs` for runs given by their places. -/
theorem stepO_of_runs' {c : CExpr P.R.signature} {o Q : ℕ} {RA RB : List PRun}
    (hc : (Cat.runsLetters ws RA, Cat.runsLetters ws RB) ∈ compPairs (Cat.plusProgram ws) c o)
    (hp : RA.map (·.2.1) = RB.map (·.2.1)) {i : ℕ} {R R₂ : PRun} (hR : RA[i]? = some R) (hR₂ : RB[i]? = some R₂)
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) :
    StepO Cat ws c o Q (Cat.runBlock ws Q R kd) (Cat.runBlock ws Q R₂ kd) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hR
  obtain ⟨hi₂, rfl⟩ := List.getElem?_eq_some_iff.mp hR₂
  exact stepO_of_runs Cat ws hc hp hi hk

theorem dualPorts_app_getElem? (ps : List (ℕ × Bool)) {j : ℕ} (hj : j < ps.length) :
    (dualPorts ps ++ ps)[j]? = some (dualP ps[ps.length - 1 - j]) ∧
      (dualPorts ps ++ ps)[2 * ps.length - 1 - j]? = some ps[ps.length - 1 - j] := by
  constructor
  · rw [List.getElem?_append_left (by simp [dualPorts]; omega)]
    simp only [dualPorts, List.getElem?_map, List.getElem?_reverse (by omega : j < ps.length)]
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  · rw [List.getElem?_append_right (by simp [dualPorts]; omega)]
    simp only [dualPorts, List.length_map, List.length_reverse]
    rw [show 2 * ps.length - 1 - j - ps.length = ps.length - 1 - j by omega, List.getElem?_eq_getElem (by omega)]

theorem mirror_port {l : List PRun} {ps : List (ℕ × Bool)} (hl : l.map (·.2.1) = dualPorts ps ++ ps) {j : ℕ}
    (hj : j < ps.length) {R R' : PRun} (hR : l[j]? = some R) (hR' : l[2 * ps.length - 1 - j]? = some R') :
    R'.2.1 = dualP R.2.1 := by
  have e1 := runs_port hl hR
  have e2 := runs_port hl hR'
  obtain ⟨d1, d2⟩ := dualPorts_app_getElem? ps hj
  rw [d1] at e1; rw [d2] at e2
  rw [← Option.some.inj e1, ← Option.some.inj e2, dualP_dualP]

/-- **The occurrences at mirror runs of the source of a cap are joined by bands.** -/
theorem capPorts_chain (Q : ℕ) : ∀ (ps : List (ℕ × Bool)) (o j : ℕ) (R R' : PRun) (kd : ℕ × Bool),
    (Cat.capRuns ws ps o)[j]? = some R → (Cat.capRuns ws ps o)[2 * ps.length - 1 - j]? = some R' → j < ps.length →
    kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1 →
    ChainO Cat ws (Cat.capPorts ws ps) o Q (Cat.runBlock ws Q R kd) (Cat.runBlock ws Q R' (Cat.flipK ws Q R.2.1 kd))
  | [], _, j, _, _, _, _, _, hj, _ => by simp at hj
  | [p], o, j, R, R', kd, hR, hR', hj, hk => by
      simp only [List.length_cons, List.length_nil] at hj
      obtain rfl : j = 0 := by omega
      simp only [PlusCatalogue.capRuns, List.getElem?_cons_zero, Option.some.injEq, List.length_cons,
        List.length_nil] at hR hR'
      simp only [show 2 * (0 + 1) - 1 - 0 = 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hR'
      subst hR hR'
      simp only at hk ⊢
      have hk0 := flipK_mem Cat ws hk
      rw [dualP_dualP] at hk0
      have e := runBlock_bwd Cat ws Q o p hk0
      rw [show Cat.flipK ws Q p (Cat.flipK ws Q (dualP p) kd) = kd by
        have := flipK_flipK Cat ws hk; rwa [dualP_dualP] at this] at e
      rw [e]
      exact Relation.EqvGen.refl _
  | p :: q :: ps, o, j, R, R', kd, hR, hR', hj, hk => by
      set la := leafCount (Cat.idPorts ws (dualPorts (q :: ps)))
      set lb := leafCount (Cat.idPorts ws (q :: ps))
      set A := idRuns (dualPorts (q :: ps)) o
      set B := idRuns (q :: ps) (o + la + 1)
      set I := Cat.capRuns ws (q :: ps) (o + (la + (1 + lb)))
      set n := (q :: ps).length with hn
      have hA : A.length = n := by simp only [A, length_idRuns, dualPorts, List.length_map, List.length_reverse, n]
      have hB : B.length = n := length_idRuns _ _
      have hI : I.length = 2 * n := length_capRuns Cat ws _ _
      have hS : Cat.capRuns ws (p :: q :: ps) o = A ++ ([(o + la, dualP p, true), (o + la, p, false)] ++ B) := rfl
      have hn' : n = ps.length + 1 := by simp [n]
      have hlen : (p :: q :: ps).length = n + 1 := by simp [n]
      rw [hlen] at hj hR'
      rw [hS] at hR hR'
      have hc : (Cat.runsLetters ws (A ++ B), Cat.runsLetters ws I) ∈
          compPairs (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o := by
        have e1 : Cat.runsLetters ws (A ++ B) = tgtL (Cat.plusProgram ws) (.tensor (Cat.idPorts ws (dualPorts (q :: ps)))
            (.tensor (CExpr.cap p) (Cat.idPorts ws (q :: ps)))) o := by
          rw [tgtL_capFirst, tgtL_idPorts_runs, tgtL_idPorts_runs]
          simp only [PlusCatalogue.runsLetters, List.flatMap_append, A, B]; rfl
        have e2 : Cat.runsLetters ws I = srcLs (Cat.plusProgram ws) (Cat.capPorts ws (q :: ps))
            (o + leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts (q :: ps)))
              (.tensor (CExpr.cap (S := P.R.signature) p) (Cat.idPorts ws (q :: ps))))) := by
          rw [srcLs_capPorts_runs]; rfl
        rw [e1, e2]
        simp only [PlusCatalogue.capPorts, compPairs, List.mem_cons]
        exact Or.inl rfl
      have hpAB : (A ++ B).map (fun R : PRun => R.2.1) = dualPorts (q :: ps) ++ (q :: ps) := by
        rw [List.map_append, idRuns_ports, idRuns_ports]
      have hports : (A ++ B).map (fun R : PRun => R.2.1) = I.map (fun R : PRun => R.2.1) := by
        rw [hpAB, capRuns_ports]
      have rlAB : ∀ R₀ ∈ A ++ B, RunLeaf Cat ws (Cat.capPorts ws (p :: q :: ps)) o R₀ := by
        intro R₀ h
        rcases List.mem_append.mp h with h | h
        · exact RunLeaf.comp_left (RunLeaf.tensor_left (runLeaf_idRuns Cat ws _ _ h))
        · exact RunLeaf.comp_left (RunLeaf.tensor_right (RunLeaf.tensor_right (runLeaf_idRuns Cat ws _ _ h)))
      have rlI : ∀ R₀ ∈ I, RunLeaf Cat ws (Cat.capPorts ws (p :: q :: ps)) o R₀ := by
        intro R₀ h
        exact RunLeaf.comp_right (runLeaf_capRuns Cat ws _ _ h)
      -- the chain through the inner cap, from a run of the joint to its mirror run
      have through : ∀ (i : ℕ), i < n → ∀ (Ra Rb : PRun) (k : ℕ × Bool), (A ++ B)[i]? = some Ra →
          (A ++ B)[2 * n - 1 - i]? = some Rb → k ∈ portOccs (Cat.plusProgram ws) Q Ra.2.1 →
          ChainO Cat ws (Cat.capPorts ws (p :: q :: ps)) o Q (Cat.runBlock ws Q Ra k)
            (Cat.runBlock ws Q Rb (Cat.flipK ws Q Ra.2.1 k)) := by
        intro i hi Ra Rb k ha hb hk'
        obtain ⟨RI, hRI⟩ : ∃ RI, I[i]? = some RI := ⟨_, List.getElem?_eq_getElem (by rw [hI]; omega)⟩
        obtain ⟨RI', hRI'⟩ : ∃ RI', I[2 * n - 1 - i]? = some RI' :=
          ⟨_, List.getElem?_eq_getElem (by rw [hI]; omega)⟩
        have pa : RI.2.1 = Ra.2.1 := by
          have e1 := runs_port (capRuns_ports Cat ws (q :: ps) _) hRI
          have e2 := runs_port hpAB ha
          rw [e1] at e2; exact Option.some.inj e2
        have pb : RI'.2.1 = Rb.2.1 := by
          have e1 := runs_port (capRuns_ports Cat ws (q :: ps) _) hRI'
          have e2 := runs_port hpAB hb
          rw [e1] at e2; exact Option.some.inj e2
        have pab : Rb.2.1 = dualP Ra.2.1 := mirror_port hpAB hi ha hb
        have s1 := stepO_of_runs' Cat ws hc hports ha hRI hk'
        have hkI : k ∈ portOccs (Cat.plusProgram ws) Q RI.2.1 := by rw [pa]; exact hk'
        have ih := capPorts_chain Q (q :: ps) _ i RI RI' k hRI hRI' hi hkI
        rw [pa] at ih
        have hk2 : Cat.flipK ws Q Ra.2.1 k ∈ portOccs (Cat.plusProgram ws) Q Rb.2.1 := by
          rw [pab]; exact flipK_mem Cat ws hk'
        have s2 := stepO_of_runs' Cat ws hc hports hb hRI' hk2
        have o1 := (rlAB Ra (List.mem_of_getElem? ha)).occ Cat ws hk'
        have o2 := (rlI RI (List.mem_of_getElem? hRI)).occ Cat ws hkI
        have o3 := (rlAB Rb (List.mem_of_getElem? hb)).occ Cat ws hk2
        have o4 := (rlI RI' (List.mem_of_getElem? hRI')).occ Cat ws (by rw [pb]; exact hk2)
        exact (Relation.EqvGen.rel _ _ ⟨o1, o2, s1⟩).trans _ _ _ ((ChainO.comp_right ih).trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨o3, o4, s2⟩)))
      by_cases hjn : j < n
      · rw [List.getElem?_append_left (by rw [hA]; exact hjn)] at hR
        rw [List.getElem?_append_right (by rw [hA]; omega), hA, List.getElem?_append_right (by simp; omega)] at hR'
        simp only [List.length_cons, List.length_nil] at hR'
        refine through j hjn R R' kd (by rw [List.getElem?_append_left (by rw [hA]; exact hjn)]; exact hR) ?_ hk
        rw [List.getElem?_append_right (by rw [hA]; omega), hA]
        convert hR' using 2; omega
      · obtain rfl : j = n := by omega
        rw [List.getElem?_append_right (by rw [hA]), hA, Nat.sub_self] at hR
        rw [List.getElem?_append_right (by rw [hA]; omega), hA,
          show 2 * (n + 1) - 1 - n - n = 1 by omega] at hR'
        rw [List.getElem?_append_left (by simp)] at hR hR'
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hR hR'
        subst hR hR'
        simp only at hk ⊢
        have hk0 := flipK_mem Cat ws hk
        rw [dualP_dualP] at hk0
        have e := runBlock_bwd Cat ws Q (o + la) p hk0
        rw [show Cat.flipK ws Q p (Cat.flipK ws Q (dualP p) kd) = kd by
          have := flipK_flipK Cat ws hk; rwa [dualP_dualP] at this] at e
        rw [e]
        exact Relation.EqvGen.refl _

/-- **Runs at the same places of a composite, after equally long prefixes, carry the same occurrences one band
apart.** -/
theorem stepO_of_runs_mid {c : CExpr P.R.signature} {o Q : ℕ} {T₁ T₂ S₁ S₂ : List (ℕ × ℕ)} {RA RB : List PRun}
    (hc : (T₁ ++ Cat.runsLetters ws RA ++ T₂, S₁ ++ Cat.runsLetters ws RB ++ S₂) ∈ compPairs (Cat.plusProgram ws) c o)
    (hl : T₁.length = S₁.length) (hp : RA.map (·.2.1) = RB.map (·.2.1)) {i : ℕ} {R R₂ : PRun}
    (hR : RA[i]? = some R) (hR₂ : RB[i]? = some R₂) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) :
    StepO Cat ws c o Q (Cat.runBlock ws Q R kd) (Cat.runBlock ws Q R₂ kd) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hR
  obtain ⟨hi₂, rfl⟩ := List.getElem?_eq_some_iff.mp hR₂
  have hport : (RB[i]).2.1 = (RA[i]).2.1 := by
    have := congrArg (fun l => l[i]?) hp
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi₂, Option.map_some,
      Option.some.injEq] at this
    exact this.symm
  refine ⟨_, _, hc, fun p hp' => ⟨T₁.length + ((Cat.runsLetters ws (RA.take i)).length + Cat.occPos ws Q kd p),
    ?_, ?_⟩⟩
  · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        rw [runsLetters_split Cat ws RA i hi]; simp only [List.length_append, length_runLetters]
        have := runOccPos_lt Cat ws Q hk hp'; omega),
      runsLetters_split Cat ws RA i hi, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_runLetters]; exact runOccPos_lt Cat ws Q hk hp')]
    exact runBlock_letter Cat ws Q _ hk hp'
  · rw [List.append_assoc, hl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      length_runsLetters_take Cat ws RA RB hp i,
      List.getElem?_append_left (by
        rw [runsLetters_split Cat ws RB i hi₂]; simp only [List.length_append, length_runLetters]
        have := runOccPos_lt Cat ws Q hk hp'; rw [hport]; omega),
      runsLetters_split Cat ws RB i hi₂, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_runLetters, hport]; exact runOccPos_lt Cat ws Q hk hp')]
    exact runBlock_letter Cat ws Q _ (by rw [hport]; exact hk) hp'

/-! ## The bands of a rotated content -/

theorem dualPorts_invol (ps : List (ℕ × Bool)) : dualPorts (dualPorts ps) = ps := by
  simp [dualPorts, List.map_reverse, List.map_map, Function.comp_def]

section RotE

variable {x : CExpr P.R.signature} {Y C : List (ℕ × Bool)}

/-- **The composite after the cup of `Y^∨`**: the target of the cup against the identities on `Y^∨` and on `Y`. -/
theorem rotE_outer (hsrc : runSrc (Cat.plusProgram ws) x 0 = []) :
    (Cat.runsLetters ws (Cat.cupRuns ws (dualPorts Y) 0),
      Cat.runsLetters ws (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y))) ++
        idRuns Y (Cat.rotE2 ws x Y))) ∈ compPairs (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 := by
  have e1 := tgtL_cupPorts_runs Cat ws (dualPorts Y) 0
  have hxs : srcLs (Cat.plusProgram ws) x (Cat.rotD ws Y) = [] := by
    rw [srcLs, runSrc_offset _ x, hsrc]; rfl
  have e2 : srcLs (Cat.plusProgram ws) (.comp (.tensor (Cat.idPorts ws (dualPorts Y)) (.tensor x (Cat.idPorts ws Y)))
      (.tensor (Cat.capPorts ws Y) (Cat.idPorts ws (C ++ Y)))) (0 + leafCount (Cat.cupPorts ws (dualPorts Y))) =
      Cat.runsLetters ws (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y))) ++ idRuns Y (Cat.rotE2 ws x Y)) := by
    change srcLs (Cat.plusProgram ws) (.tensor (Cat.idPorts ws (dualPorts Y)) (.tensor x (Cat.idPorts ws Y)))
      (0 + leafCount (Cat.cupPorts ws (dualPorts Y))) = _
    rw [Nat.zero_add, srcLs_tensor, srcLs_tensor, srcLs_idPorts, srcLs_idPorts,
      show leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) = Cat.rotD ws Y from rfl,
      hxs, List.nil_append, tgtL_idPorts_runs, tgtL_idPorts_runs]
    simp only [PlusCatalogue.runsLetters, List.flatMap_append]; rfl
  rw [← e1, ← e2]
  simp only [PlusCatalogue.rotE, compPairs, List.mem_cons]
  exact Or.inl rfl

/-- **The composite before the cap of `Y`**: the target of the content between its identities against the source of
the cap and the identities on `C Y`. -/
theorem rotE_inner :
    (Cat.runsLetters ws (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y)))) ++
        tgtL (Cat.plusProgram ws) x (Cat.rotD ws Y) ++ Cat.runsLetters ws (idRuns Y (Cat.rotE2 ws x Y)),
      Cat.runsLetters ws (Cat.capRuns ws Y (Cat.rotEL ws x Y)) ++
        Cat.runsLetters ws (idRuns (C ++ Y) (Cat.rotE3 ws x Y))) ∈
      compPairs (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 := by
  have eL : leafCount (Cat.cupPorts ws (dualPorts Y)) + (leafCount (Cat.idPorts ws (dualPorts Y)) +
      (leafCount x + leafCount (Cat.idPorts ws Y))) = Cat.rotEL ws x Y := by
    simp only [PlusCatalogue.rotEL, PlusCatalogue.rotE2, PlusCatalogue.rotD]; omega
  have e1 : tgtL (Cat.plusProgram ws) (.tensor (Cat.idPorts ws (dualPorts Y)) (.tensor x (Cat.idPorts ws Y)))
      (0 + leafCount (Cat.cupPorts ws (dualPorts Y))) =
      Cat.runsLetters ws (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y)))) ++
        tgtL (Cat.plusProgram ws) x (Cat.rotD ws Y) ++ Cat.runsLetters ws (idRuns Y (Cat.rotE2 ws x Y)) := by
    rw [Nat.zero_add, tgtL_tensor, tgtL_tensor, tgtL_idPorts_runs, tgtL_idPorts_runs, List.append_assoc]; rfl
  have e2 : srcLs (Cat.plusProgram ws) (.tensor (Cat.capPorts ws Y) (Cat.idPorts ws (C ++ Y)))
      (0 + leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Y))
        (.tensor x (Cat.idPorts ws Y)))) =
      Cat.runsLetters ws (Cat.capRuns ws Y (Cat.rotEL ws x Y)) ++
        Cat.runsLetters ws (idRuns (C ++ Y) (Cat.rotE3 ws x Y)) := by
    rw [srcLs_tensor, srcLs_idPorts, srcLs_capPorts_runs, tgtL_idPorts_runs]
    simp only [leafCount, Nat.zero_add]
    rw [eL]; rfl
  rw [← e1, ← e2]
  simp only [PlusCatalogue.rotE, compPairs, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (Or.inl rfl))

end RotE

section RotLift

variable {x : CExpr P.R.signature} {Y C : List (ℕ × Bool)}

theorem rotE_eq : Cat.rotE ws x Y C = .comp (Cat.cupPorts ws (dualPorts Y))
    (.comp (.tensor (Cat.idPorts ws (dualPorts Y)) (.tensor x (Cat.idPorts ws Y)))
      (.tensor (Cat.capPorts ws Y) (Cat.idPorts ws (C ++ Y)))) := rfl

theorem rotEL_eq : 0 + leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (CExpr.tensor
    (Cat.idPorts ws (dualPorts Y)) (.tensor x (Cat.idPorts ws Y))) = Cat.rotEL ws x Y := by
  simp only [leafCount, PlusCatalogue.rotEL, PlusCatalogue.rotE2, PlusCatalogue.rotD]; omega

theorem runLeaf_rot_cu {R : PRun} (h : RunLeaf Cat ws (Cat.cupPorts ws (dualPorts Y)) 0 R) :
    RunLeaf Cat ws (Cat.rotE ws x Y C) 0 R := by rw [rotE_eq]; exact h.comp_left

theorem runLeaf_rot_i1 {R : PRun} (h : RunLeaf Cat ws (Cat.idPorts ws (dualPorts Y))
    (leafCount (Cat.cupPorts ws (dualPorts Y))) R) : RunLeaf Cat ws (Cat.rotE ws x Y C) 0 R := by
  rw [rotE_eq]; refine RunLeaf.comp_right (RunLeaf.comp_left (RunLeaf.tensor_left ?_)); rw [Nat.zero_add]; exact h

theorem runLeaf_rot_i2 {R : PRun} (h : RunLeaf Cat ws (Cat.idPorts ws Y) (Cat.rotE2 ws x Y) R) :
    RunLeaf Cat ws (Cat.rotE ws x Y C) 0 R := by
  rw [rotE_eq]; refine RunLeaf.comp_right (RunLeaf.comp_left (RunLeaf.tensor_right (RunLeaf.tensor_right ?_)))
  rw [Nat.zero_add]; exact h

theorem runLeaf_rot_ca {R : PRun} (h : RunLeaf Cat ws (Cat.capPorts ws Y) (Cat.rotEL ws x Y) R) :
    RunLeaf Cat ws (Cat.rotE ws x Y C) 0 R := by
  rw [rotE_eq]; refine RunLeaf.comp_right (RunLeaf.comp_right (RunLeaf.tensor_left ?_))
  rw [rotEL_eq]; exact h

theorem runLeaf_rot_i3 {R : PRun} (h : RunLeaf Cat ws (Cat.idPorts ws (C ++ Y)) (Cat.rotE3 ws x Y) R) :
    RunLeaf Cat ws (Cat.rotE ws x Y C) 0 R := by
  rw [rotE_eq]; refine RunLeaf.comp_right (RunLeaf.comp_right (RunLeaf.tensor_right ?_))
  rw [rotEL_eq]; exact h

theorem chainO_rot_cu {Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws (Cat.cupPorts ws (dualPorts Y)) 0 Q B B') :
    ChainO Cat ws (Cat.rotE ws x Y C) 0 Q B B' := by rw [rotE_eq]; exact h.comp_left

theorem chainO_rot_ca {Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws (Cat.capPorts ws Y) (Cat.rotEL ws x Y) Q B B') :
    ChainO Cat ws (Cat.rotE ws x Y C) 0 Q B B' := by
  rw [rotE_eq]; refine ChainO.comp_right (ChainO.comp_right (ChainO.tensor_left ?_))
  rw [rotEL_eq]; exact h

end RotLift

theorem dualPorts_getElem?' (Y : List (ℕ × Bool)) {k : ℕ} (hk : k < Y.length) :
    (dualPorts Y)[k]? = (Y[Y.length - 1 - k]?).map dualP := by
  simp only [dualPorts, List.getElem?_map, List.getElem?_reverse hk]; rfl

section RotPath

variable {x : CExpr P.R.signature} {Y C : List (ℕ × Bool)}

theorem runsLetters_append (A B : List PRun) :
    Cat.runsLetters ws (A ++ B) = Cat.runsLetters ws A ++ Cat.runsLetters ws B := by
  simp [PlusCatalogue.runsLetters]

theorem length_runsLetters (A : List PRun) :
    (Cat.runsLetters ws A).length = Cat.pLen ws (A.map (·.2.1)) := by
  simp only [PlusCatalogue.runsLetters, List.length_flatMap, length_runLetters, PlusCatalogue.pLen, List.map_map]
  rfl

/-- **The occurrences of a node in a port of `Y` at the wires of the rotation are joined by bands**: at the identities
on `C Y`, on `Y`, the cup of `Y^∨` (both halves), the identities on `Y^∨` and the cap of `Y` (both halves). -/
theorem rotE_path (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) (Q : ℕ) {i : ℕ}
    (hi : i < Y.length) {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q Y[i])
    {R3 R2 Rc2 Rc1 R1 Ra1 Ra2 : PRun}
    (h3 : (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[C.length + i]? = some R3)
    (h2 : (idRuns Y (Cat.rotE2 ws x Y))[i]? = some R2)
    (hc2 : (Cat.cupRuns ws (dualPorts Y) 0)[Y.length + i]? = some Rc2)
    (hc1 : (Cat.cupRuns ws (dualPorts Y) 0)[Y.length - 1 - i]? = some Rc1)
    (h1 : (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y))))[Y.length - 1 - i]? = some R1)
    (ha1 : (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length - 1 - i]? = some Ra1)
    (ha2 : (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length + i]? = some Ra2) :
    ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd) (Cat.runBlock ws Q R2 kd) ∧
    ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd) (Cat.runBlock ws Q Rc2 kd) ∧
    ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd) (Cat.runBlock ws Q Rc1 (Cat.flipK ws Q Y[i] kd)) ∧
    ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd) (Cat.runBlock ws Q R1 (Cat.flipK ws Q Y[i] kd)) ∧
    ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd) (Cat.runBlock ws Q Ra1 (Cat.flipK ws Q Y[i] kd)) ∧
    ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd) (Cat.runBlock ws Q Ra2 kd) := by
  set n := Y.length with hn
  set kd' := Cat.flipK ws Q Y[i] kd with hkd'
  have hk' : kd' ∈ portOccs (Cat.plusProgram ws) Q (dualP Y[i]) := flipK_mem Cat ws hk
  have hkk : Cat.flipK ws Q (dualP Y[i]) kd' = kd := flipK_flipK Cat ws hk
  have hdY : (dualPorts Y).length = n := by simp [dualPorts, n]
  have hYi : Y[i]? = some Y[i] := List.getElem?_eq_getElem hi
  have dYi : (dualPorts Y)[n - 1 - i]? = some (dualP Y[i]) := by
    rw [dualPorts_getElem?' Y (by omega), show n - 1 - (n - 1 - i) = i by omega, hYi]; rfl
  -- the ports of the runs
  have p3 : R3.2.1 = Y[i] := by
    have := runs_port (idRuns_ports (C ++ Y) _) h3
    rw [List.getElem?_append_right (by omega), show C.length + i - C.length = i by omega, hYi] at this
    exact (Option.some.inj this).symm
  have p2 : R2.2.1 = Y[i] := by
    have := runs_port (idRuns_ports Y _) h2
    rw [hYi] at this; exact (Option.some.inj this).symm
  have pc2 : Rc2.2.1 = Y[i] := by
    have := runs_port (cupRuns_ports Cat ws _ _) hc2
    rw [dualPorts_invol, List.getElem?_append_right (by omega), hdY, Nat.add_sub_cancel_left, hYi] at this
    exact (Option.some.inj this).symm
  have pc1 : Rc1.2.1 = dualP Y[i] := by
    have := runs_port (cupRuns_ports Cat ws _ _) hc1
    rw [List.getElem?_append_left (by omega), dYi] at this
    exact (Option.some.inj this).symm
  have p1 : R1.2.1 = dualP Y[i] := by
    have := runs_port (idRuns_ports _ _) h1
    rw [dYi] at this; exact (Option.some.inj this).symm
  have pa1 : Ra1.2.1 = dualP Y[i] := by
    have := runs_port (capRuns_ports Cat ws _ _) ha1
    rw [List.getElem?_append_left (by omega), dYi] at this
    exact (Option.some.inj this).symm
  have pa2 : Ra2.2.1 = Y[i] := by
    have := runs_port (capRuns_ports Cat ws _ _) ha2
    rw [List.getElem?_append_right (by omega), hdY, Nat.add_sub_cancel_left, hYi] at this
    exact (Option.some.inj this).symm
  -- the occurrences
  have o3 := (runLeaf_rot_i3 Cat ws (runLeaf_idRuns Cat ws _ _ (List.mem_of_getElem? h3))).occ Cat ws
    (Q := Q) (kd := kd) (by rw [p3]; exact hk)
  have o2 := (runLeaf_rot_i2 Cat ws (C := C) (runLeaf_idRuns Cat ws _ _ (List.mem_of_getElem? h2))).occ Cat ws
    (Q := Q) (kd := kd) (by rw [p2]; exact hk)
  have oc2 := (runLeaf_rot_cu Cat ws (x := x) (C := C) (runLeaf_cupRuns Cat ws _ _ (List.mem_of_getElem? hc2))).occ
    Cat ws (Q := Q) (kd := kd) (by rw [pc2]; exact hk)
  have oc1 := (runLeaf_rot_cu Cat ws (x := x) (C := C) (runLeaf_cupRuns Cat ws _ _ (List.mem_of_getElem? hc1))).occ
    Cat ws (Q := Q) (kd := kd') (by rw [pc1]; exact hk')
  have o1 := (runLeaf_rot_i1 Cat ws (x := x) (C := C) (runLeaf_idRuns Cat ws _ _ (List.mem_of_getElem? h1))).occ
    Cat ws (Q := Q) (kd := kd') (by rw [p1]; exact hk')
  have oa1 := (runLeaf_rot_ca Cat ws (C := C) (runLeaf_capRuns Cat ws _ _ (List.mem_of_getElem? ha1))).occ
    Cat ws (Q := Q) (kd := kd') (by rw [pa1]; exact hk')
  have oa2 := (runLeaf_rot_ca Cat ws (C := C) (runLeaf_capRuns Cat ws _ _ (List.mem_of_getElem? ha2))).occ
    Cat ws (Q := Q) (kd := kd) (by rw [pa2]; exact hk)
  -- the inner composite
  have hin := rotE_inner Cat ws (x := x) (Y := Y) (C := C)
  have hcap := runsLetters_append Cat ws (List.take n (Cat.capRuns ws Y (Cat.rotEL ws x Y)))
    (List.drop n (Cat.capRuns ws Y (Cat.rotEL ws x Y)))
  rw [List.take_append_drop] at hcap
  have hI3 := runsLetters_append Cat ws (List.take C.length (idRuns (C ++ Y) (Cat.rotE3 ws x Y)))
    (List.drop C.length (idRuns (C ++ Y) (Cat.rotE3 ws x Y)))
  rw [List.take_append_drop] at hI3
  have hcapP : (List.take n (Cat.capRuns ws Y (Cat.rotEL ws x Y))).map (·.2.1) = dualPorts Y := by
    rw [List.map_take, capRuns_ports, List.take_left' hdY]
  have hI1P : (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y)))).map (·.2.1) = dualPorts Y :=
    idRuns_ports _ _
  have hI2P : (idRuns Y (Cat.rotE2 ws x Y)).map (·.2.1) = Y := idRuns_ports _ _
  have hI3P : (List.drop C.length (idRuns (C ++ Y) (Cat.rotE3 ws x Y))).map (·.2.1) = Y := by
    rw [List.map_drop, idRuns_ports, List.drop_left]
  -- the step from the identities on `Y^∨` to the first half of the cap
  have s1a : StepO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R1 kd') (Cat.runBlock ws Q Ra1 kd') := by
    refine stepO_of_runs_mid Cat ws (T₁ := []) (S₁ := []) (RA := idRuns (dualPorts Y) _)
      (RB := List.take n (Cat.capRuns ws Y (Cat.rotEL ws x Y)))
      (T₂ := tgtL (Cat.plusProgram ws) x (Cat.rotD ws Y) ++ Cat.runsLetters ws (idRuns Y (Cat.rotE2 ws x Y)))
      (S₂ := Cat.runsLetters ws (List.drop n (Cat.capRuns ws Y (Cat.rotEL ws x Y))) ++
        Cat.runsLetters ws (idRuns (C ++ Y) (Cat.rotE3 ws x Y))) ?_ rfl (by rw [hI1P, hcapP]) h1
      (by rw [List.getElem?_take_of_lt (by omega)]; exact ha1) (by rw [p1]; exact hk')
    have := hin
    rw [hcap] at this
    simpa only [List.nil_append, List.append_assoc] using this
  -- the step from the identities on `Y` to the identities on `C Y`
  have hTC : (List.take C.length (idRuns (C ++ Y) (Cat.rotE3 ws x Y))).map (·.2.1) = C := by
    rw [List.map_take, idRuns_ports, List.take_left]
  have s32 : StepO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R2 kd) (Cat.runBlock ws Q R3 kd) := by
    refine stepO_of_runs_mid Cat ws
      (T₁ := Cat.runsLetters ws (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y)))) ++
        tgtL (Cat.plusProgram ws) x (Cat.rotD ws Y)) (T₂ := [])
      (S₁ := Cat.runsLetters ws (Cat.capRuns ws Y (Cat.rotEL ws x Y)) ++
        Cat.runsLetters ws (List.take C.length (idRuns (C ++ Y) (Cat.rotE3 ws x Y)))) (S₂ := [])
      (RA := idRuns Y (Cat.rotE2 ws x Y)) (RB := List.drop C.length (idRuns (C ++ Y) (Cat.rotE3 ws x Y)))
      ?_ ?_ (by rw [hI2P, hI3P]) h2 (by rw [List.getElem?_drop]; exact h3) (by rw [p2]; exact hk)
    · have := hin
      rw [hI3] at this
      simpa only [List.append_nil, List.append_assoc] using this
    · rw [List.length_append, List.length_append, length_runsLetters, length_runsLetters, length_runsLetters, hI1P,
        capRuns_ports, hTC, tgtL_offset, List.length_map, hm, pLen_dualPorts, pLen_append, pLen_dualPorts]
      omega
  -- the steps after the cup
  have hout := rotE_outer Cat ws (x := x) (Y := Y) (C := C) hsrc
  have hOP : (Cat.cupRuns ws (dualPorts Y) 0).map (·.2.1) =
      (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y))) ++ idRuns Y (Cat.rotE2 ws x Y)).map (·.2.1) := by
    rw [cupRuns_ports, dualPorts_invol, List.map_append, hI1P, hI2P]
  have hI1len : (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y)))).length = n := by
    rw [length_idRuns, hdY]
  have h2' : (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y))) ++
      idRuns Y (Cat.rotE2 ws x Y))[n + i]? = some R2 := by
    rw [List.getElem?_append_right (by omega), hI1len, Nat.add_sub_cancel_left]; exact h2
  have s2c : StepO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q Rc2 kd) (Cat.runBlock ws Q R2 kd) :=
    stepO_of_runs' Cat ws hout hOP hc2 h2' (by rw [pc2]; exact hk)
  have s1c : StepO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q Rc1 kd') (Cat.runBlock ws Q R1 kd') :=
    stepO_of_runs' Cat ws hout hOP hc1 (by rw [List.getElem?_append_left (by omega)]; exact h1)
      (by rw [pc1]; exact hk')
  -- the cup and the cap
  have cc := cupPorts_chain Cat ws Q (dualPorts Y) 0 (n - 1 - i) Rc1 Rc2 kd' hc1
    (by rw [hdY, show 2 * n - 1 - (n - 1 - i) = n + i by omega]; exact hc2) (by omega) (by rw [pc1]; exact hk')
  rw [pc1, hkk] at cc
  have ca := capPorts_chain Cat ws Q Y _ (n - 1 - i) Ra1 Ra2 kd' ha1
    (by rw [show 2 * Y.length - 1 - (n - 1 - i) = n + i by omega]; exact ha2) (by omega) (by rw [pa1]; exact hk')
  rw [pa1, hkk] at ca
  have c32 : ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd) (Cat.runBlock ws Q R2 kd) :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨o2, o3, s32⟩)
  have c2c : ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R2 kd) (Cat.runBlock ws Q Rc2 kd) :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨oc2, o2, s2c⟩)
  have ccc : ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q Rc2 kd) (Cat.runBlock ws Q Rc1 kd') :=
    Relation.EqvGen.symm _ _ (chainO_rot_cu Cat ws cc)
  have c1c : ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q Rc1 kd') (Cat.runBlock ws Q R1 kd') :=
    Relation.EqvGen.rel _ _ ⟨oc1, o1, s1c⟩
  have c1a : ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R1 kd') (Cat.runBlock ws Q Ra1 kd') :=
    Relation.EqvGen.rel _ _ ⟨o1, oa1, s1a⟩
  have cca : ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q Ra1 kd') (Cat.runBlock ws Q Ra2 kd) :=
    chainO_rot_ca Cat ws ca
  have t1 := c32.trans _ _ _ c2c
  have t2 := t1.trans _ _ _ ccc
  have t3 := t2.trans _ _ _ c1c
  have t4 := t3.trans _ _ _ c1a
  exact ⟨c32, t1, t2, t3, t4, t4.trans _ _ _ cca⟩

end RotPath

end SymPlGH.Paper.Section14Record
