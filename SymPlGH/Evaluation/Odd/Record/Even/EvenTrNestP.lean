module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripPassP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTrSegsP

/-!
# The nest of the segments of a port word as programs

See Section 14. The stored value of the nested subdivision over a list of segments (`nestSegs`) is read
off the tables of the pass of the stored values in two passes over the segments: the first carries the inner port from
segment to segment and lists every segment with the port before it (`nestPorts`), the second composes the stored values
of the segments from the last one, at every column (`nestStep`, `nestVals`). On the tables of the pass over a list of
ports closed under the next ports, the two passes give the nest (`nestVals_eq`). As programs both are capped folds
(`nestPortsProgram`, `nestValsProgram`): the ports of the first are ports of the tables or the first port, and the stored values of
the second gain at most one in weight per segment, so neither reaches its cap (`nestPortsProgram_run`, `nestValsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram Letter dualLetter)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Complexity.TM2ThreadedListFold

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The model -/

section Model

variable (PT : ProbeTables M hsize Λ val) {π : Type} [DecidableEq π] (ports : List π) (tabs : List (NTab PT π))

/-- The stored value of a segment at a port and a column, at the twist `1`, read off the tables. -/
def segVal (k : ℕ × Bool × R.Perms) (Q : π) (c : Fin M.blocks) : StripVal PT :=
  svLook PT ports tabs k.1 (k.2.1, k.2.2, k.2.2, Q, 1, c)

/-- **The segments with the inner ports before them**, read off the tables. -/
def nestPorts : List (ℕ × Bool × R.Perms) → π → List ((ℕ × Bool × R.Perms) × π)
  | [], _ => []
  | k :: ks, Q => (k, Q) :: nestPorts ks (ptLook PT ports tabs k.1 k.2.1 Q)

/-- **One step of the composition from the last segment**: the stored value of the segment at its port, composed with
the stored values of the segments after it at the column it reaches. -/
def nestStep (V : Fin M.blocks → StripVal PT) (kq : (ℕ × Bool × R.Perms) × π) : Fin M.blocks → StripVal PT :=
  fun c => compVal PT (segVal PT ports tabs kq.1 kq.2 c) (V (segVal PT ports tabs kq.1 kq.2 c).1)

/-- **The stored values of the nest over the segments**, at every column, read off the tables. -/
def nestVals (ks : List (ℕ × Bool × R.Perms)) (Q : π) : Fin M.blocks → StripVal PT :=
  (nestPorts PT ports tabs ks Q).reverse.foldl (nestStep PT ports tabs) (fun c => idVal PT c)

/-- The nested ports of a list of segments are one per segment. -/
theorem length_nestPorts : ∀ (ks : List (ℕ × Bool × R.Perms)) (Q : π), (nestPorts PT ports tabs ks Q).length = ks.length
  | [], _ => rfl
  | k :: ks, Q => by simp [nestPorts, length_nestPorts ks]

/-- The nested strip values of `k :: ks`: the nest step at `k` applied to the nested values of `ks` at the port looked
up for `k`. -/
theorem nestVals_cons (k : ℕ × Bool × R.Perms) (ks : List (ℕ × Bool × R.Perms)) (Q : π) :
    nestVals PT ports tabs (k :: ks) Q =
      nestStep PT ports tabs (nestVals PT ports tabs ks (ptLook PT ports tabs k.1 k.2.1 Q)) (k, Q) := by
  simp only [nestVals, nestPorts, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

end Model

/-! ## The nest of the transport -/

section Link

variable (Pt : ProbeTables M hsize Λ val) (P : DecoProgram) (D : DecoReading R) (tr : Letter → ℕ → ℕ)
  (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry) (Gl : List ℕ)

/-- **The two passes over the tables of the pass of the stored values give the nest of the segments**, at segments of
the program and a port of a list closed under the next ports. -/
theorem nestVals_eq (hport : ∀ a Q, Q ∈ Gl → tr a Q ∈ Gl) :
    ∀ (ks : List (ℕ × Bool × R.Perms)), (∀ k ∈ ks, k.1 < P.length) → ∀ Q ∈ Gl, ∀ c,
      nestVals Pt Gl (stripTabs Pt P D tr (fun x => dualLetter x) id id gateE idE 1 Gl P.length) ks Q c =
        nestSegs Pt P D tr gateE idE ks Q c
  | [], _, Q, _, c => rfl
  | k :: ks, hks, Q, hQ, c => by
      have hk : k.1 < P.length := hks k List.mem_cons_self
      have hc := stripPass_correct (PT := Pt) (PD := P) (D := D) (wl := fun x => dualLetter x) (sF := id) (sD := id)
        (gateE := gateE) (idE := idE) (tC := 1) hport P.length k.1 hk
      have hpt := hc.1 k.2.1 Q hQ
      have hsv : ∀ c', segVal Pt Gl (stripTabs Pt P D tr (fun x => dualLetter x) id id gateE idE 1 Gl P.length) k Q c' =
          stripMemo Pt P D tr (fun x => dualLetter x) id id gateE idE 1 k.1 k.2.1 k.2.2 k.2.2 Q 1 c' :=
        fun c' => hc.2 k.2.1 k.2.2 k.2.2 Q 1 c' hQ
      have hQ' : portMemo P tr (fun x => dualLetter x) k.1 k.2.1 Q ∈ Gl := by
        rw [portMemo_spec]
        exact innerPort_mem hport _ Q hQ
      rw [nestVals_cons]
      unfold nestStep
      dsimp only
      rw [hsv, hpt, nestVals_eq hport ks (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) _ hQ', nestSegs]

/-- **The segments of a port word are nodes of the program.** -/
theorem trSegs_lt_length : ∀ (i : ℕ) (b : Bool) (g : R.Perms), ∀ k ∈ trSegs P D i b g, k.1 < P.length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro b g k hk
  rw [trSegs] at hk
  have hi : P.node i ≠ .empty → i < P.length := fun h => by
    by_contra hi
    exact h (List.getD_eq_default _ _ (Nat.le_of_not_lt hi))
  rcases hn : P.node i with _ | p | ⟨l, r⟩ | j | ⟨hd, j⟩ <;> rw [hn] at hk
  · simp at hk
  · simp at hk
  · have hi' := hi (by rw [hn]; simp)
    by_cases hl : l < i <;> by_cases hr : r < i
    · simp only [hl, hr, ↓reduceDIte] at hk
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hk
        split at hk
        · exact ih l hl false g k hk
        · rcases List.mem_cons.mp hk with rfl | hk
          · simp only; omega
          · exact ih r hr false g k hk
      · simp only [↓reduceIte] at hk
        split at hk
        · exact ih r hr true g k hk
        · rcases List.mem_cons.mp hk with rfl | hk
          · simp only; omega
          · exact ih l hl true g k hk
    · simp only [hl, hr, ↓reduceDIte] at hk
      exact ih l hl b g k hk
    · simp only [hl, hr, ↓reduceDIte] at hk
      exact ih r hr b g k hk
    · simp [hl, hr] at hk
  · by_cases hj : j < i
    · simp only [hj, ↓reduceDIte] at hk
      exact ih j hj (!b) g k hk
    · simp [hj] at hk
  · by_cases hj : j < i
    · simp only [hj, ↓reduceDIte] at hk
      exact ih j hj b (g * D.decoVal hd) k hk
    · simp [hj] at hk

end Link

/-! ## The first pass: the ports -/

section Ports

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {π : Type} [DecidableEq π]
  (eπ : BitEncoding π) (ports : List π)

/-- The state of the first pass: the tables, the inner port and the segments listed with their ports. -/
abbrev NPS (PT : ProbeTables M hsize Λ val) (π : Type) :=
  List (NTab PT π) × π × List ((ℕ × Bool × R.Perms) × π)

/-- The encoding of a segment with its port. -/
abbrev kqBits : BitEncoding ((ℕ × Bool × R.Perms) × π) := prodBitEncoding (segKeyBits R) eπ

/-- The encoding of the state of the first pass. -/
abbrev npsBits : BitEncoding (NPS PT π) :=
  prodBitEncoding (listBitEncoding (ntabBits PT LB eπ)) (prodBitEncoding eπ (listBitEncoding (kqBits (R := R) eπ)))

/-- **One step of the first pass**: the segment listed with the port before it, the port carried past it. -/
def nestPortStepProgram : Program (NPS PT π × (ℕ × Bool × R.Perms)) (NPS PT π)
    (prodBitEncoding (npsBits PT LB eπ) (segKeyBits R)) (npsBits PT LB eπ) :=
  let X := prodBitEncoding (npsBits PT LB eπ) (segKeyBits R)
  let st : Program _ (NPS PT π) X (npsBits PT LB eπ) := projectFirst _ _
  let tabs : Program _ (List (NTab PT π)) X (listBitEncoding (ntabBits PT LB eπ)) := (projectFirst _ _).comp st
  let Q : Program _ π X eπ := (projectFirst _ _).comp ((projectSecond _ _).comp st)
  let acc : Program _ (List ((ℕ × Bool × R.Perms) × π)) X (listBitEncoding (kqBits eπ)) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp st)
  let k : Program _ (ℕ × Bool × R.Perms) X (segKeyBits R) := projectSecond _ _
  tabs.fanout ((ptLookProgram PT LB eπ ports tabs ((projectFirst _ _).comp k) ((projectFirst _ _).comp
    ((projectSecond _ _).comp k)) Q).fanout (appP acc (singleProgram (k.fanout Q))))

/-- One step of the program of the nested ports looks up the next port and records the segment with its port. -/
theorem nestPortStepProgram_run (tabs : List (NTab PT π)) (Q : π) (acc : List ((ℕ × Bool × R.Perms) × π))
    (k : ℕ × Bool × R.Perms) :
    (nestPortStepProgram PT LB eπ ports).run ((tabs, Q, acc), k) =
      (tabs, ptLook PT ports tabs k.1 k.2.1 Q, acc ++ [(k, Q)]) := by
  simp [nestPortStepProgram, ptLookProgram_run]

/-- Folding the step of the nested ports gives the last port and appends the nested ports. -/
theorem nestPortStep_foldl (tabs : List (NTab PT π)) :
    ∀ (ks : List (ℕ × Bool × R.Perms)) (Q : π) (acc : List ((ℕ × Bool × R.Perms) × π)),
      ks.foldl (fun s x => (nestPortStepProgram PT LB eπ ports).run (s, x)) (tabs, Q, acc) =
        (tabs, (ks.foldl (fun Q k => ptLook PT ports tabs k.1 k.2.1 Q) Q), acc ++ nestPorts PT ports tabs ks Q)
  | [], Q, acc => by simp [nestPorts]
  | k :: ks, Q, acc => by
      rw [List.foldl_cons, nestPortStepProgram_run, nestPortStep_foldl tabs ks]
      simp [nestPorts]

/-- A port read off the tables is the given port or a port of the tables. -/
theorem ptLook_size_le (tabs : List (NTab PT π)) (i : ℕ) (b : Bool) (Q : π) :
    eπ.size (ptLook PT ports tabs i b Q) ≤ max (eπ.size Q) ((listBitEncoding (ntabBits PT LB eπ)).size tabs) := by
  unfold ptLook
  by_cases hi : i < tabs.length
  · rw [List.getD_eq_getElem _ _ hi]
    have ht := elementSize_le_listBitEncodingSize (ntabBits PT LB eπ) (List.getElem_mem hi)
    generalize tabs[i] = t at ht
    obtain ⟨ps, vs⟩ := t
    dsimp only
    rw [show (ntabBits PT LB eπ).size (ps, vs) =
      2 * (listBitEncoding eπ).size ps + 1 + (listBitEncoding (svBits PT LB)).size vs from prodBitEncoding_size _ _ _]
      at ht
    by_cases hj : (pKeys ports).idxOf (b, Q) < ps.length
    · rw [List.getD_eq_getElem _ _ hj]
      have hp := elementSize_le_listBitEncodingSize eπ (List.getElem_mem hj)
      omega
    · rw [List.getD_eq_default ps Q (by omega)]
      exact le_max_left _ _
  · rw [List.getD_eq_default tabs ([], []) (by omega)]
    simp only [List.getD_nil]
    exact le_max_left _ _

/-- The constant of the cap of the first pass. -/
def nestPortCapC : ℕ := 16

/-- **The first pass as a program**: from the tables, the first port and the segments, the segments listed with their
ports. -/
def nestPortsProgram [Inhabited π] :
    Program ((List (NTab PT π) × π) × List (ℕ × Bool × R.Perms)) (List ((ℕ × Bool × R.Perms) × π))
    (prodBitEncoding (prodBitEncoding (listBitEncoding (ntabBits PT LB eπ)) eπ) (listBitEncoding (segKeyBits R)))
    (listBitEncoding (kqBits eπ)) :=
  let X := prodBitEncoding (prodBitEncoding (listBitEncoding (ntabBits PT LB eπ)) eπ) (listBitEncoding (segKeyBits R))
  let init : Program _ (NPS PT π) X (npsBits PT LB eπ) :=
    ((projectFirst _ _).comp (projectFirst _ _)).fanout (((projectSecond _ _).comp (projectFirst _ _)).fanout
      (constant _ _ []))
  (projectSecond _ _).comp ((projectSecond _ _).comp
    ((boundedFold (npsBits PT LB eπ) (segKeyBits R) (nestPortStepProgram PT LB eπ ports) (([], default, []) : NPS PT π)
      nestPortCapC 2).comp (init.fanout (projectSecond _ _))))

/-- **The first pass lists the segments with their ports.** -/
theorem nestPortsProgram_run [Inhabited π] (tabs : List (NTab PT π)) (Q : π) (ks : List (ℕ × Bool × R.Perms)) :
    (nestPortsProgram PT LB eπ ports).run ((tabs, Q), ks) = nestPorts PT ports tabs ks Q := by
  have e1 : (nestPortsProgram PT LB eπ ports).run ((tabs, Q), ks) =
      ((boundedFold (npsBits PT LB eπ) (segKeyBits R) (nestPortStepProgram PT LB eπ ports) (([], default, []) : NPS PT π)
        nestPortCapC 2).run ((tabs, Q, []), ks)).2.2 := rfl
  rw [e1, boundedFold_run, nestPortStep_foldl]
  · simp
  · intro consumed remaining hsplit
    set N := (prodBitEncoding (npsBits PT LB eπ) (listBitEncoding (segKeyBits R))).size ((tabs, Q, []), ks) with hN
    have eN : N = 2 * (2 * (listBitEncoding (ntabBits PT LB eπ)).size tabs + 1 +
        (2 * eπ.size Q + 1 + (listBitEncoding (kqBits (R := R) eπ)).size [])) + 1 +
        (listBitEncoding (segKeyBits R)).size ks := by
      rw [hN]; simp only [npsBits, prodBitEncoding_size]
    have hT : (listBitEncoding (ntabBits PT LB eπ)).size tabs ≤ N := by omega
    have hQ : eπ.size Q ≤ N := by omega
    have hks : ∀ k ∈ consumed, (segKeyBits R).size k ≤ N := fun k hk => by
      have hk' : k ∈ ks := by rw [hsplit]; exact List.mem_append_left _ hk
      have := elementSize_le_listBitEncodingSize (segKeyBits R) hk'
      omega
    have hlen : consumed.length ≤ N := by
      have h1 := congrArg List.length hsplit
      simp only [List.length_append] at h1
      have := length_le_listBitEncodingSize (segKeyBits R) ks
      omega
    unfold stateAfter
    rw [nestPortStep_foldl]
    -- the ports of the pass stay within the first port and the ports of the tables
    have hport : ∀ (l : List (ℕ × Bool × R.Perms)) (Q' : π), eπ.size Q' ≤ N →
        eπ.size (l.foldl (fun Q k => ptLook PT ports tabs k.1 k.2.1 Q) Q') ≤ N := by
      intro l
      induction l with
      | nil => intro Q' h; exact h
      | cons k l ih =>
          intro Q' h
          apply ih
          show eπ.size (ptLook PT ports tabs k.1 k.2.1 Q') ≤ N
          have := ptLook_size_le PT LB eπ ports tabs k.1 k.2.1 Q'
          omega
    have hlist : ∀ (l : List (ℕ × Bool × R.Perms)) (Q' : π), eπ.size Q' ≤ N → (∀ k ∈ l, (segKeyBits R).size k ≤ N) →
        ∀ kq ∈ nestPorts PT ports tabs l Q', (kqBits (R := R) eπ).size kq ≤ 2 * N + 1 + N := by
      intro l
      induction l with
      | nil => intro Q' _ _ kq hkq; simp [nestPorts] at hkq
      | cons k l ih =>
          intro Q' hQ' hl kq hkq
          simp only [nestPorts, List.mem_cons] at hkq
          rcases hkq with rfl | hkq
          · have := hl k List.mem_cons_self
            rw [show (kqBits (R := R) eπ).size (k, Q') = 2 * (segKeyBits R).size k + 1 + eπ.size Q' from
              prodBitEncoding_size _ _ _]
            omega
          · exact ih _ (by have := ptLook_size_le PT LB eπ ports tabs k.1 k.2.1 Q'; omega)
              (fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')) kq hkq
    have hL := listBitEncoding_size_le (kqBits (R := R) eπ) (nestPorts PT ports tabs consumed Q) (2 * N + 1 + N)
      (hlist consumed Q hQ hks)
    rw [length_nestPorts] at hL
    have hP := hport consumed Q hQ
    simp only [npsBits, prodBitEncoding_size, List.nil_append, nestPortCapC]
    have hm : consumed.length * (2 * N + 1 + N + 1) ≤ N * (3 * N + 2) := by
      have := Nat.mul_le_mul_right (3 * N + 2) hlen
      have e : 2 * N + 1 + N + 1 = 3 * N + 2 := by ring
      rw [e]
      exact this
    have e2 : 16 * (N + 1) ^ 2 = 6 * (N * N) + 4 * N + (10 * (N * N) + 28 * N + 16) := by ring
    have e3 : N * (3 * N + 2) = 3 * (N * N) + 2 * N := by ring
    rw [e2]
    omega

end Ports

/-! ## The second pass: the stored values -/

section Vals

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {π : Type} [DecidableEq π]
  (eπ : BitEncoding π) (ports : List π)

/-- The state of the second pass: the tables and the stored values at every column. -/
abbrev NVS (PT : ProbeTables M hsize Λ val) (π : Type) := List (NTab PT π) × (Fin M.blocks → StripVal PT)

/-- The encoding of the state of the second pass. -/
abbrev nvsBits : BitEncoding (NVS PT π) := prodBitEncoding (listBitEncoding (ntabBits PT LB eπ)) (svColBits PT LB)

/-- A column of stored values read at a column, as a program. -/
def svColGetProgram (c : Fin M.blocks) : Program (Fin M.blocks × (Fin M.blocks → StripVal PT)) (StripVal PT)
    (prodBitEncoding (finBitEncoding M.blocks) (svColBits PT LB)) (svBits PT LB) :=
  selectFiniteProgram (finBitEncoding M.blocks) (svColBits PT LB) (svBits PT LB)
    (fun c' => finitePiGet (fun _ => svBits PT LB) c') (idVal PT c)

/-- The program reading a column of strip values returns its entry. -/
@[simp] theorem svColGetProgram_run (c c' : Fin M.blocks) (V : Fin M.blocks → StripVal PT) :
    (svColGetProgram PT LB c).run (c', V) = V c' := by
  simp [svColGetProgram]

/-- **One step of the second pass**: the stored value of a segment at its port composed with the stored values of the
segments after it, at every column. -/
def nestValStepProgram : Program (NVS PT π × ((ℕ × Bool × R.Perms) × π)) (NVS PT π)
    (prodBitEncoding (nvsBits PT LB eπ) (kqBits (R := R) eπ)) (nvsBits PT LB eπ) :=
  let X := prodBitEncoding (nvsBits PT LB eπ) (kqBits (R := R) eπ)
  let tabs : Program _ (List (NTab PT π)) X (listBitEncoding (ntabBits PT LB eπ)) :=
    (projectFirst _ _).comp (projectFirst _ _)
  let V : Program _ (Fin M.blocks → StripVal PT) X (svColBits PT LB) := (projectSecond _ _).comp (projectFirst _ _)
  let k : Program _ (ℕ × Bool × R.Perms) X (segKeyBits R) := (projectFirst _ _).comp (projectSecond _ _)
  let Q : Program _ π X eπ := (projectSecond _ _).comp (projectSecond _ _)
  let key (c : Fin M.blocks) : Program _ (SKey R M π) X (skeyBits R M eπ) :=
    ((projectFirst _ _).comp ((projectSecond _ _).comp k)).fanout (((projectSecond _ _).comp ((projectSecond _ _).comp
      k)).fanout (((projectSecond _ _).comp ((projectSecond _ _).comp k)).fanout (Q.fanout
        ((constant _ permsBits 1).fanout (constant _ (finBitEncoding M.blocks) c)))))
  let sv (c : Fin M.blocks) : Program _ (StripVal PT) X (svBits PT LB) :=
    svLookProgram PT LB eπ ports tabs ((projectFirst _ _).comp k) (key c)
  tabs.fanout (tableFixedPrograms _ (svBits PT LB) fun c =>
    (compValProgram PT LB).comp ((sv c).fanout ((svColGetProgram PT LB c).comp (((projectFirst _ _).comp (sv c)).fanout V))))

/-- One step of the program of the nested values applies the nest step. -/
theorem nestValStepProgram_run (tabs : List (NTab PT π)) (V : Fin M.blocks → StripVal PT)
    (kq : (ℕ × Bool × R.Perms) × π) :
    (nestValStepProgram PT LB eπ ports).run ((tabs, V), kq) = (tabs, nestStep PT ports tabs V kq) := by
  refine Prod.ext rfl ?_
  funext c
  simp [nestValStepProgram, nestStep, segVal, svLookProgram_run]

/-- Folding the step of the nested values folds the nest step. -/
theorem nestValStep_foldl (tabs : List (NTab PT π)) :
    ∀ (l : List ((ℕ × Bool × R.Perms) × π)) (V : Fin M.blocks → StripVal PT),
      l.foldl (fun s x => (nestValStepProgram PT LB eπ ports).run (s, x)) (tabs, V) =
        (tabs, l.foldl (nestStep PT ports tabs) V)
  | [], V => rfl
  | kq :: l, V => by rw [List.foldl_cons, nestValStepProgram_run, nestValStep_foldl tabs l, List.foldl_cons]

/-- A stored value read off the tables is a stored value of the tables or the identity. -/
theorem svWt_svLook_le (tabs : List (NTab PT π)) (i : ℕ) (k : SKey R M π) :
    svWt PT LB (svLook PT ports tabs i k) ≤ max ((listBitEncoding (ntabBits PT LB eπ)).size tabs) (LB.wt 1) := by
  unfold svLook
  have hid : svWt PT LB (idVal PT k.2.2.2.2.2) ≤ LB.wt 1 := by
    rw [svWt_eq_storedW]; exact storedW_idVal _
  by_cases hi : i < tabs.length
  · rw [List.getD_eq_getElem _ _ hi]
    have ht := elementSize_le_listBitEncodingSize (ntabBits PT LB eπ) (List.getElem_mem hi)
    generalize tabs[i] = t at ht
    obtain ⟨ps, vs⟩ := t
    dsimp only
    rw [show (ntabBits PT LB eπ).size (ps, vs) =
      2 * (listBitEncoding eπ).size ps + 1 + (listBitEncoding (svBits PT LB)).size vs from prodBitEncoding_size _ _ _]
      at ht
    by_cases hj : (sKeys R M ports).idxOf k < vs.length
    · rw [List.getD_eq_getElem _ _ hj]
      have hv := elementSize_le_listBitEncodingSize (svBits PT LB) (List.getElem_mem hj)
      have hw := svWt_le_size (LB := LB) (vs[(sKeys R M ports).idxOf k]'hj)
      omega
    · rw [List.getD_eq_default vs _ (by omega)]
      exact le_trans hid (le_max_right _ _)
  · rw [List.getD_eq_default tabs ([], []) (by omega)]
    simp only [List.getD_nil]
    exact le_trans hid (le_max_right _ _)

/-- **One step of the second pass adds at most one to the weights of the stored values.** -/
theorem svColWt_nestStep (tabs : List (NTab PT π)) (V : Fin M.blocks → StripVal PT)
    (kq : (ℕ × Bool × R.Perms) × π) :
    svColWt PT LB (nestStep PT ports tabs V kq) ≤
      max (max ((listBitEncoding (ntabBits PT LB eπ)).size tabs) (LB.wt 1)) (svColWt PT LB V) + 1 := by
  refine Finset.sup_le fun c _ => ?_
  unfold nestStep
  have h1 := storedW_compVal (P := PT) (LB := LB) (segVal PT ports tabs kq.1 kq.2 c)
    (V (segVal PT ports tabs kq.1 kq.2 c).1)
  rw [← svWt_eq_storedW, ← svWt_eq_storedW, ← svWt_eq_storedW] at h1
  have h2 := svWt_svLook_le PT LB eπ ports tabs kq.1.1 (kq.1.2.1, kq.1.2.2, kq.1.2.2, kq.2, 1, c)
  have h3 := svWt_le_svColWt (LB := LB) V (segVal PT ports tabs kq.1 kq.2 c).1
  unfold segVal at h1 h3 ⊢
  omega

/-- The constant of the cap of the second pass. -/
def nestValCapC : ℕ := 2 * (M.blocks * (svBnd PT LB 0 + svSlope PT LB * (LB.wt 1 + 2) + 1) + 1) + 4

/-- **The second pass as a program**: from the tables, the stored values of the identities at every column and the
segments with their ports from the last one, the stored values of the nest at every column. -/
def nestValsProgram : Program (List (NTab PT π) × List ((ℕ × Bool × R.Perms) × π)) (Fin M.blocks → StripVal PT)
    (prodBitEncoding (listBitEncoding (ntabBits PT LB eπ)) (listBitEncoding (kqBits (R := R) eπ))) (svColBits PT LB) :=
  let X := prodBitEncoding (listBitEncoding (ntabBits PT LB eπ)) (listBitEncoding (kqBits (R := R) eπ))
  let init : Program _ (NVS PT π) X (nvsBits PT LB eπ) :=
    (projectFirst _ _).fanout (constant _ (svColBits PT LB) fun c => idVal PT c)
  (projectSecond _ _).comp ((boundedFold (nvsBits PT LB eπ) (kqBits (R := R) eπ) (nestValStepProgram PT LB eπ ports)
    (([], fun c => idVal PT c) : NVS PT π) (nestValCapC PT LB) 1).comp
      (init.fanout ((reverseFramedList _).comp (projectSecond _ _))))

/-- **The second pass composes the stored values of the segments from the last one.** -/
theorem nestValsProgram_run (tabs : List (NTab PT π)) (ks : List (ℕ × Bool × R.Perms)) (Q : π) :
    (nestValsProgram PT LB eπ ports).run (tabs, nestPorts PT ports tabs ks Q) = nestVals PT ports tabs ks Q := by
  have e1 : (nestValsProgram PT LB eπ ports).run (tabs, nestPorts PT ports tabs ks Q) =
      ((boundedFold (nvsBits PT LB eπ) (kqBits (R := R) eπ) (nestValStepProgram PT LB eπ ports)
        (([], fun c => idVal PT c) : NVS PT π) (nestValCapC PT LB) 1).run
          ((tabs, fun c => idVal PT c), (nestPorts PT ports tabs ks Q).reverse)).2 := rfl
  rw [e1, boundedFold_run, nestValStep_foldl]
  · rfl
  · intro consumed remaining hsplit
    set N := (prodBitEncoding (nvsBits PT LB eπ) (listBitEncoding (kqBits (R := R) eπ))).size
      ((tabs, fun c => idVal PT c), (nestPorts PT ports tabs ks Q).reverse) with hN
    have eN : N = 2 * (2 * (listBitEncoding (ntabBits PT LB eπ)).size tabs + 1 +
        (svColBits PT LB).size (fun c => idVal PT c)) + 1 +
        (listBitEncoding (kqBits (R := R) eπ)).size (nestPorts PT ports tabs ks Q).reverse := by
      rw [hN]; simp only [nvsBits, prodBitEncoding_size]
    have hT : (listBitEncoding (ntabBits PT LB eπ)).size tabs ≤ N := by omega
    have hlen : consumed.length ≤ N := by
      have h1 := congrArg List.length hsplit
      simp only [List.length_append] at h1
      have := length_le_listBitEncodingSize (kqBits (R := R) eπ) (nestPorts PT ports tabs ks Q).reverse
      omega
    unfold stateAfter
    rw [nestValStep_foldl]
    have hw : ∀ (l : List ((ℕ × Bool × R.Perms) × π)) (V : Fin M.blocks → StripVal PT),
        svColWt PT LB (l.foldl (nestStep PT ports tabs) V) ≤ max (max N (LB.wt 1)) (svColWt PT LB V) + l.length := by
      intro l
      induction l with
      | nil => intro V; simp
      | cons kq l ih =>
          intro V
          rw [List.foldl_cons]
          have h1 := ih (nestStep PT ports tabs V kq)
          have h2 := svColWt_nestStep PT LB eπ ports tabs V kq
          simp only [List.length_cons]
          omega
    have h0 : svColWt PT LB (fun c => idVal PT c) ≤ LB.wt 1 :=
      Finset.sup_le fun c _ => by rw [svWt_eq_storedW]; exact storedW_idVal c
    have hW := hw consumed (fun c => idVal PT c)
    have hS := svColBits_size_le (LB := LB) (consumed.foldl (nestStep PT ports tabs) (fun c => idVal PT c))
      (w := 0 + (2 * N + LB.wt 1)) (by omega)
    rw [svBnd_add] at hS
    simp only [nvsBits, prodBitEncoding_size, nestValCapC]
    have e5 : 2 * (M.blocks * (svBnd PT LB 0 + svSlope PT LB * (2 * N + LB.wt 1) + 1) + 1) =
        2 * (M.blocks * svBnd PT LB 0) + 4 * (M.blocks * svSlope PT LB * N) +
          2 * (M.blocks * (svSlope PT LB * LB.wt 1)) + 2 * M.blocks + 2 := by ring
    have e6 : (2 * (M.blocks * (svBnd PT LB 0 + svSlope PT LB * (LB.wt 1 + 2) + 1) + 1) + 4) * (N + 1) ^ 1 =
        2 * (M.blocks * svBnd PT LB 0 * N) + 2 * (M.blocks * (svSlope PT LB * LB.wt 1) * N) +
          4 * (M.blocks * svSlope PT LB * N) + 2 * (M.blocks * N) + 6 * N + 2 * (M.blocks * svBnd PT LB 0) +
            2 * (M.blocks * (svSlope PT LB * LB.wt 1)) + 4 * (M.blocks * svSlope PT LB) + 2 * M.blocks + 6 := by ring
    rw [e5] at hS
    rw [e6]
    omega

end Vals

end SymPlGH.Evaluation.Odd.Record.EvenProg
