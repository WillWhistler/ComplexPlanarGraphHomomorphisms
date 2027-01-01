module

public import SymPlGH.Even.Direct.TD.TDFrameRanks
public import SymPlGH.Even.Direct.Elim.ElimTypedElim
public import SymPlGH.Even.Direct.CarriedCover

/-!
# The runs of the elimination typed at the twists of the frames

Lemmas 13.25 and 14.37 (every key so generated is typed by the propagation rules), on the
elimination of Lemmas 14.23, 14.34 and 14.37 (entering frames are substituted at the cap that joins the ends).

Read a state at a right lift `ρ`: its ports at the left lifts of the rest of the row (`rowPortLift`), its leaves at
the twists of its occurrences at `ρ` (`leafTwAt`, Lemma 13.25: a composite inherits the twists of its occurrences) and
its frames at values `ν`. Every run of every port of a state is typed at the lifts of its row (`PortsTypedL`) when this
holds after the step of the elimination taking the state, at the right lift before the step:

* a rotation by a port `p` multiplies the right lift by the permutation of the word of `p` (`rotLiftBack`); it
  multiplies the runs it moves by the inverse of the top label, the twist of the state, which carries them from the
  lift of the first port to the lift of the last (Lemma 13.25; `portsTypedL_rotKW`);
* a tensor product reads its first arm at the left lift of the row of the second and moves the leaves of the second
  arm, the members of each arm reading only its variables (`portsTypedL_tensor`);
* at a cap whose equations `ν` solves at the leaves of the state, the substitutions of the cap are invisible
  (`capSubst_solved`) and the two runs of every pair with a frame agree (`capFrameEqs_agree`): the entering runs of the
  cap are typed rank by rank from the leaving runs joined to them (`portsTypedL_capState`).

Along the elimination the marked states stay in order for the typing, their members reading only their variables
(`elimInv_elimStepM`). Starting from the end of the elimination, where every row is empty and every node is read at the
lift one, the lifts of the elimination are pulled back step by step (`elimLift`), keyed by the rows, distinct since the
ports of the nodes are; every run of every node and of every cap state is typed at the lifts of its row at the lifts of
the elimination (`portsTypedL_eliminateM`), at the twists of the frames, each equation of a cap read at the leaves of
its cap state (`portsTypedL_frameTwist`). The running lifts of the runs are kept by the steps (`runLiftAt_rotKW`,
`runLiftAt_tensor_left`, `runLiftAt_tensor_right`, `runLiftAt_cap_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

namespace AccTerm

/-- **The variables of a term are below `n`.** -/
def VarsBelow (n : ℕ) : AccTerm → Prop
  | var i => i < n
  | frame _ => True
  | one => True
  | mul a b => VarsBelow n a ∧ VarsBelow n b
  | inv a => VarsBelow n a

/-- **A term with its variables below `n` reads only the leaves below `n`.** -/
theorem eval_congr_leaves {G : Type} [Group G] {n : ℕ} {l l' : ℕ → G} (h : ∀ j < n, l j = l' j) (fr : ℕ → G) :
    ∀ a : AccTerm, VarsBelow n a → a.eval l fr = a.eval l' fr
  | var i, hi => h i hi
  | frame _, _ => rfl
  | one, _ => rfl
  | mul a b, hab => by simp only [eval, eval_congr_leaves h fr a hab.1, eval_congr_leaves h fr b hab.2]
  | inv a, ha => by simp only [eval, eval_congr_leaves h fr a ha]

/-- Variable bounds hold for every larger bound. -/
theorem VarsBelow.mono {m n : ℕ} (hmn : m ≤ n) : ∀ a : AccTerm, VarsBelow m a → VarsBelow n a
  | var _, h => by simp only [VarsBelow] at h ⊢; omega
  | frame _, _ => trivial
  | one, _ => trivial
  | mul a b, h => ⟨VarsBelow.mono hmn a h.1, VarsBelow.mono hmn b h.2⟩
  | inv a, h => VarsBelow.mono hmn a h

/-- Shifting a term by `k` raises its variable bound by `k`. -/
theorem varsBelow_shift (k n : ℕ) : ∀ a : AccTerm, VarsBelow n a → VarsBelow (k + n) (shift k a)
  | var _, h => by simp only [shift, VarsBelow] at h ⊢; omega
  | frame _, _ => trivial
  | one, _ => trivial
  | mul a b, h => ⟨varsBelow_shift k n a h.1, varsBelow_shift k n b h.2⟩
  | inv a, h => varsBelow_shift k n a h

/-- Substituting a bounded term into a bounded term keeps the bound. -/
theorem varsBelow_subst {n j : ℕ} {M : AccTerm} (hM : VarsBelow n M) :
    ∀ a : AccTerm, VarsBelow n a → VarsBelow n (subst j M a)
  | var _, h => h
  | frame k, _ => by
      by_cases hk : k = j
      · simp only [subst, hk, ↓reduceIte]
        exact hM
      · simp only [subst, hk, ↓reduceIte]
        trivial
  | one, _ => trivial
  | mul a b, h => ⟨varsBelow_subst hM a h.1, varsBelow_subst hM b h.2⟩
  | inv a, h => varsBelow_subst hM a h

/-- The frame of a bounded term is bounded. -/
theorem varsBelow_frameOf {n : ℕ} : ∀ (a : AccTerm) {P : AccTerm} {j : ℕ}, frameOf a = some (P, j) →
    VarsBelow n a → VarsBelow n P
  | var _, _, _, h, _ => by simp [frameOf] at h
  | frame _, _, _, h, _ => by
      simp only [frameOf, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      trivial
  | one, _, _, h, _ => by simp [frameOf] at h
  | mul Q a, P, j, h, hv => by
      cases hf : frameOf a with
      | none => simp [frameOf, hf] at h
      | some r =>
          simp only [frameOf, hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          exact ⟨hv.1, varsBelow_frameOf a (P := r.1) (j := r.2) (by rw [hf]) hv.2⟩
  | inv _, _, _, h, _ => by simp [frameOf] at h

/-- A pair substitution of bounded terms is bounded. -/
theorem varsBelow_pairSubst {n : ℕ} {a b : AccTerm} (ha : VarsBelow n a) (hb : VarsBelow n b) {c : AccTerm}
    (hc : VarsBelow n c) : VarsBelow n (pairSubst a b c) := by
  unfold pairSubst
  cases hf : frameOf a with
  | none => exact hc
  | some r =>
      obtain ⟨Q, j⟩ := r
      exact varsBelow_subst (M := .mul (.inv Q) b) (And.intro (varsBelow_frameOf a (P := Q) hf ha) hb) c hc

/-- **The substitutions of a cap keep the variables below `n`** when the runs of its pairs have them below `n`. -/
theorem varsBelow_capSubst {n : ℕ} : ∀ (k : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ k →
    (∀ q ∈ ps, VarsBelow n q.1 ∧ VarsBelow n q.2) → ∀ c, VarsBelow n c → VarsBelow n (capSubst ps c)
  | _, [], _, _, c, hc => by rw [capSubst_nil]; exact hc
  | 0, _ :: _, h, _, _, _ => absurd h (by simp)
  | k + 1, (a, b) :: rest, hl, hps, c, hc => by
      rw [capSubst_cons, Function.comp_apply]
      have ha := hps (a, b) List.mem_cons_self
      refine varsBelow_capSubst k _ (by simp only [List.length_map]; simp at hl; omega) (fun q hq => ?_) _
        (varsBelow_pairSubst ha.1 ha.2 hc)
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      have := hps r (List.mem_cons_of_mem _ hr)
      exact ⟨varsBelow_pairSubst ha.1 ha.2 this.1, varsBelow_pairSubst ha.1 ha.2 this.2⟩

/-- **The variables of the top label of an expression** are those of the expression. -/
theorem varsBelow_rootTerm {m : ℕ} {S : CouponSignature m} : ∀ (c : CExpr S) (b : ℕ),
    VarsBelow (b + (CExpr.varKinds c).length) (rootTerm c b)
  | .occ _, b => by simp [rootTerm, VarsBelow, CExpr.varKinds]
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp f g, b => ⟨VarsBelow.mono (by simp only [CExpr.varKinds, List.length_append]; omega) _
      (varsBelow_rootTerm g _), VarsBelow.mono (by simp only [CExpr.varKinds, List.length_append]; omega) _
      (varsBelow_rootTerm f b)⟩
  | .tensor f g, b => ⟨VarsBelow.mono (by simp only [CExpr.varKinds, List.length_append]; omega) _
      (varsBelow_rootTerm f b), VarsBelow.mono (by simp only [CExpr.varKinds, List.length_append]; omega) _
      (varsBelow_rootTerm g _)⟩

/-- A member of a list of member lists, or the unit, has its variables below `n` when every member does. -/
theorem varsBelow_getD_getD {n : ℕ} {mss : List (List AccTerm)} (h : ∀ ms ∈ mss, ∀ m ∈ ms, VarsBelow n m)
    (k i : ℕ) : VarsBelow n ((mss.getD k []).getD i .one) := by
  by_cases hk : k < mss.length
  · rw [List.getD_eq_getElem _ _ hk]
    by_cases hi : i < mss[k].length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem hk) _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]
      trivial
  · rw [List.getD_eq_default mss [] (by omega : mss.length ≤ k)]
    cases i <;> trivial

end AccTerm

section Fits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (pl₀ : ℕ × Bool → H)

/-- **The leaves of an expression at the twists of their occurrences** at the right lift `ρ` Lemma 13.25. -/
def leafTwAt (c : CExpr R₀.signature) (ρ : H) : ℕ → H :=
  fun j => varTwist T ((CExpr.occLifts (outPC T X ws) ρ c).getD j none)

/-- **The members of the runs of a state read only its variables.** -/
def MemVarsIn (z : List (ℕ × Bool) × NodeW R₀) : Prop :=
  ∀ ms ∈ z.2.2.1, ∀ m ∈ ms, m.VarsBelow (CExpr.varKinds z.2.1).length

/-- **Every run of every port of a state is typed at the lifts of its row** read at the right lift
`ρ` (Lemmas 13.25 and 14.37), its member read at the leaves at the twists of the occurrences at `ρ`
and the frames at `ν`. -/
def PortsTypedL (ν : ℕ → H) (ρ : H) (z : List (ℕ × Bool) × NodeW R₀) : Prop :=
  ∀ k i, RunIdx z.1 z.2 k i → StRun T X ws st tw P segs addr z.1 z.2 ρ (leafTwAt T X ws z.2.1 ρ) ν k i

/-- **A marked state of the elimination in order for the typing at the twists of the frames**: in order for the
typing, its members reading only its variables. -/
def ElimInv (s : List (ℕ × Bool) × (NodeW R₀ × StartMarks)) : Prop :=
  StOK T X ws wp st tw P segs addr ent rr s ∧ MemVarsIn (mapSnd Prod.fst s)

/-- **The right lift of a row before `k` rotations** (as `rotKW`), from the right lift `ρ` after them: each rotation
by a port `p` multiplies the right lift by the permutation of the word of `p`. -/
def rotLiftBack : ℕ → List (ℕ × Bool) → H → H
  | 0, _, ρ => ρ
  | _ + 1, [], ρ => ρ
  | k + 1, p :: row, ρ => leftLift T.σ (portWordLetters X ws addr p) (rotLiftBack k (row ++ [p]) ρ)

variable {T X ws wp st tw P segs e0 addr ent rr pl₀}

/-- The leaf twists of an expression are its leaves. -/
theorem leafAt_leafTwAt (c : CExpr R₀.signature) (ρ : H) : LeafAt T X ws c ρ (leafTwAt T X ws c ρ) :=
  fun _ _ => rfl

/-- The leaf twists of a rotated node are those of the node with the left lift of the port. -/
theorem leafTwAt_rotNode (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (ρ : H) :
    leafTwAt T X ws (rotNode e0 addr p row c) ρ =
      leafTwAt T X ws c (leftLift T.σ (portWordLetters X ws addr p) ρ) := by
  funext j
  simp only [leafTwAt, occLifts_rotNode]

/-- The leaf twists of a capped node are those of the node. -/
theorem leafTwAt_capNode (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (ρ : H) :
    leafTwAt T X ws (capNode e0 addr p' row c) ρ = leafTwAt T X ws c ρ := by
  funext j
  simp only [leafTwAt, occLifts_capNode]

/-- Rotating a node keeps its member variables in range. -/
theorem memVarsIn_rot {p : ℕ × Bool} {row row' : List (ℕ × Bool)} {x : NodeW R₀} (h : MemVarsIn (row', x)) :
    MemVarsIn (row ++ [p], rotNodeW segs e0 addr p row x) := by
  intro ms hms m hm
  show m.VarsBelow (CExpr.varKinds (rotNodeW segs e0 addr p row x).1).length
  rw [rotNodeW_fst, varKinds_rotNode]
  have hms' : ms ∈ x.2.1.tail ++ [(x.2.1.headD []).map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a] := hms
  have hhead : ∀ a ∈ x.2.1.headD [], ∃ ms' ∈ x.2.1, a ∈ ms' := by
    intro a ha
    cases hl : x.2.1 with
    | nil => rw [hl] at ha; simp at ha
    | cons u t => rw [hl] at ha; exact ⟨u, List.mem_cons_self, ha⟩
  rcases List.mem_append.mp hms' with h1 | h1
  · exact h ms (List.mem_of_mem_tail h1) m hm
  · rw [List.mem_singleton] at h1
    subst h1
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ms', hms'', ha'⟩ := hhead a ha
    have hr := AccTerm.varsBelow_rootTerm x.1 0
    rw [Nat.zero_add] at hr
    exact ⟨hr, h ms' hms'' a ha'⟩

/-- The tensor of nodes with member variables in range has them in range. -/
theorem memVarsIn_tensor {rx ry rx' ry' : List (ℕ × Bool)} {x y : NodeW R₀} (hx : MemVarsIn (rx, x))
    (hy : MemVarsIn (ry, y)) : MemVarsIn (rx' ++ ry', tensorW x y) := by
  have hx' : ∀ ms ∈ x.2.1, ∀ m ∈ ms, m.VarsBelow (CExpr.varKinds x.1).length := hx
  have hy' : ∀ ms ∈ y.2.1, ∀ m ∈ ms, m.VarsBelow (CExpr.varKinds y.1).length := hy
  intro ms hms m hm
  show m.VarsBelow (CExpr.varKinds x.1 ++ CExpr.varKinds y.1).length
  rw [List.length_append]
  rcases List.mem_append.mp hms with h1 | h1
  · exact AccTerm.VarsBelow.mono (by omega) m (hx' ms h1 m hm)
  · obtain ⟨ms', hms', rfl⟩ := List.mem_map.mp h1
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact AccTerm.varsBelow_shift _ _ a (hy' ms' hms' a ha)

/-- Capping a node keeps its member variables in range. -/
theorem memVarsIn_cap {p' : ℕ × Bool} {row row' : List (ℕ × Bool)} {x : NodeW R₀} (h : MemVarsIn (row', x)) :
    MemVarsIn (row, capNodeW segs e0 addr ent p' row x) := by
  have hmem : ∀ ms ∈ x.2.1, ∀ m ∈ ms, m.VarsBelow (CExpr.varKinds x.1).length := h
  have hhead : ∀ (l : List (List AccTerm)), (∀ ms ∈ l, ∀ m ∈ ms, m.VarsBelow (CExpr.varKinds x.1).length) →
      ∀ a ∈ l.headD [], a.VarsBelow (CExpr.varKinds x.1).length := by
    intro l hl a ha
    cases l with
    | nil => simp at ha
    | cons u t => exact hl u List.mem_cons_self a ha
  have hpairs : ∀ q ∈ capPairs ent p' x, q.1.VarsBelow (CExpr.varKinds x.1).length ∧
      q.2.VarsBelow (CExpr.varKinds x.1).length := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    have h2 := (List.of_mem_zip hr).2
    have ha := hhead _ hmem _ (List.of_mem_zip h2).1
    have hb := hhead _ (fun ms hms => hmem ms (List.mem_of_mem_drop hms)) _
      (List.mem_reverse.mp (List.of_mem_zip h2).2)
    by_cases h1 : r.1 = true
    · simp only [h1, ↓reduceIte]
      exact ⟨ha, hb⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hb, ha⟩
  intro ms hms m hm
  show m.VarsBelow (CExpr.varKinds (capNodeW segs e0 addr ent p' row x).1).length
  rw [capNodeW_fst', varKinds_capNode]
  have hms' : ms ∈ (x.2.1.drop 2).map (List.map (capSubst (capPairs ent p' x))) := by
    rw [← members_capNodeW]
    exact hms
  obtain ⟨ms', hms'', rfl⟩ := List.mem_map.mp hms'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  exact AccTerm.varsBelow_capSubst _ _ le_rfl hpairs a (hmem ms' (List.mem_of_mem_drop hms'') a ha)

/-- Equations with leaves solved by `ν` give the equations solved at those leaves. -/
theorem solves_of_withLeaf {ν v : ℕ → H} {eqs : List (ℕ × AccTerm)}
    (h : ∀ q ∈ withLeaf v eqs, ν q.1 = q.2.1.eval q.2.2 ν) : ∀ q ∈ eqs, ν q.1 = q.2.eval v ν :=
  fun q hq => h (q.1, (q.2, v)) (List.mem_map_of_mem hq)

/-- **A rotation keeps the start readers**, backwards, at the right lift before it. -/
theorem readsAt_rot {p : ℕ × Bool} {row : List (ℕ × Bool)} {c : NodeW R₀ × StartMarks} {ρ' : H}
    (h : ReadsAt T X ws st (rotMarks c.2) (rotNodeW segs e0 addr p row c.1).1 ρ') :
    ReadsAt T X ws st c.2 c.1.1 (leftLift T.σ (portWordLetters X ws addr p) ρ') := by
  intro m hm a l hy
  refine h m hm a l ?_
  rw [rotNodeW_fst, varLifts_rotNode]
  exact hy

/-- **Rotations keep the start readers**, backwards, at the right lift before them. -/
theorem readsAt_rotKM : ∀ (k : ℕ) (s : List (ℕ × Bool) × (NodeW R₀ × StartMarks)) (ρ : H),
    ReadsAt T X ws st (rotKM segs e0 addr k s).2.2 (rotKM segs e0 addr k s).2.1.1 ρ →
      ReadsAt T X ws st s.2.2 s.2.1.1 (rotLiftBack T X ws addr k s.1 ρ)
  | 0, _, _, h => h
  | _ + 1, ([], _), _, h => h
  | k + 1, (p :: row, c), ρ, h => by
      rw [rotKM] at h
      exact readsAt_rot (readsAt_rotKM k _ ρ h)

/-- **A cap keeps the start readers**, backwards, at the same right lift. -/
theorem readsAt_capNodeW {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀} {mk : StartMarks} {ρ : H}
    (h : ReadsAt T X ws st mk (capNodeW segs e0 addr ent p' row x).1 ρ) : ReadsAt T X ws st mk x.1 ρ := by
  intro m hm a l hy
  exact h m hm a l (by rw [capNodeW_fst', varLifts_capNode]; exact hy)

/-! ## The invariants along the elimination -/

variable (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
  (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
  (empty : ws.word e0 = [])

include hmate hseg empty in
/-- **A rotation keeps a marked state in order for the typing at the twists of the frames.** -/
theorem elimInv_rot {p : ℕ × Bool} {row : List (ℕ × Bool)} {c : NodeW R₀ × StartMarks}
    (h : ElimInv T X ws wp st tw P segs addr ent rr (p :: row, c)) :
    ElimInv T X ws wp st tw P segs addr ent rr
      (row ++ [p], (rotNodeW segs e0 addr p row c.1, rotMarks c.2)) :=
  ⟨stOK_rot hmate hseg empty h.1, memVarsIn_rot h.2⟩

include hmate hseg empty in
/-- **Rotations keep a marked state in order for the typing at the twists of the frames.** -/
theorem elimInv_rotKM : ∀ (k : ℕ) (s : List (ℕ × Bool) × (NodeW R₀ × StartMarks)),
    ElimInv T X ws wp st tw P segs addr ent rr s →
      ElimInv T X ws wp st tw P segs addr ent rr (rotKM segs e0 addr k s)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      rw [rotKM]
      exact elimInv_rotKM k _ (elimInv_rot hmate hseg empty h)

/-- **The tensor product keeps marked states in order for the typing at the twists of the frames.** -/
theorem elimInv_tensor {x y : List (ℕ × Bool) × (NodeW R₀ × StartMarks)}
    (hx : ElimInv T X ws wp st tw P segs addr ent rr x) (hy : ElimInv T X ws wp st tw P segs addr ent rr y) :
    ElimInv T X ws wp st tw P segs addr ent rr
      (x.1 ++ y.1, (tensorW x.2.1 y.2.1, tensorMarks x.2.1.1 x.2.2 y.2.2)) :=
  ⟨stOK_tensor hx.1 hy.1, memVarsIn_tensor hx.2 hy.2⟩

variable (rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ)
  (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)

include hmate hseg empty mE mR entLen in
/-- **The cap of a ranked marked state whose first two ports are the two ends of a ribbon keeps it in order for the
typing at the twists of the frames.** -/
theorem elimInv_cap {e : ℕ} {b : Bool} {t : List (ℕ × Bool) × (NodeW R₀ × StartMarks)}
    (hrow : t.1 = (e, b) :: (e, !b) :: t.1.drop 2) (ht : ElimInv T X ws wp st tw P segs addr ent rr t)
    (hrk : RankInv ent rd rankOf rr t.1 t.2.1) :
    ElimInv T X ws wp st tw P segs addr ent rr
      (t.1.drop 2, (capNodeW segs e0 addr ent (e, !b) (t.1.drop 2) t.2.1, t.2.2)) :=
  ⟨stOK_capRotated hmate hseg empty mE mR entLen hrow ht.1 hrk, memVarsIn_cap ht.2⟩

/-! ## The runs typed backwards along the elimination -/

/-- **A rotation keeps the runs typed at the lifts of the row**, backwards (Lemma 13.25: moving a port to the end
conjugates the twist): the moved runs are multiplied by the inverse of the top label, the twist of the state at its
right lift `ρ`, which carries them from the lift `σ(V)⁻¹ ρ` of the first port to the lift `ρ` of the last one. -/
theorem portsTypedL_rot {p : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀}
    (hlens : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) (p :: row) x.2.1)
    (htw : TwistOK T X ws addr (p :: row) x) {ν : ℕ → H} {ρ' : H}
    (h : PortsTypedL T X ws st tw P segs addr ν ρ' (row ++ [p], rotNodeW segs e0 addr p row x)) :
    PortsTypedL T X ws st tw P segs addr ν (leftLift T.σ (portWordLetters X ws addr p) ρ') (p :: row, x) := by
  have e1 : leafTwAt T X ws (rotNodeW segs e0 addr p row x).1 ρ' =
      leafTwAt T X ws x.1 (leftLift T.σ (portWordLetters X ws addr p) ρ') := by
    rw [rotNodeW_fst, leafTwAt_rotNode]
  obtain ⟨ms, mss, hx, hmss⟩ : ∃ ms mss, x.2.1 = ms :: mss ∧ mss.length = row.length := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hlens; cases hlens
    | cons ms mss =>
        rw [h'] at hlens
        cases hlens with | cons _ b => exact ⟨ms, mss, rfl, b.length_eq.symm⟩
  intro k i hidx
  rcases k with _ | k
  · have hi : i < ms.length := by have := hidx.2; simpa [hx] using this
    have := h row.length i ⟨by simp, by rw [memberList_rot_new hx hmss]; simpa using hi⟩
    unfold StRun at this ⊢
    dsimp only at this
    rw [getD_rot_new, portLift_rot_new, member_rot_new hx hmss hi, e1] at this
    simp only [AccTerm.eval, htw _ _ ν (leafAt_leafTwAt x.1 _), mul_inv_rev, inv_inv] at this
    rw [portLift_zero, List.getD_cons_zero, hx, List.getD_cons_zero]
    exact (segTyped_lift (T := T) (X := X) (st := st) (tw := tw) (P := P) _ _ _ i _).mp this
  · have hk : k < row.length := by have := hidx.1; simp at this; omega
    have := h k i ⟨by simp; omega, by rw [memberList_rot_old hx hmss hk]; exact hidx.2⟩
    unfold StRun at this ⊢
    dsimp only at this
    rw [getD_rot_old hk, portLift_rot_old T X ws addr p row ρ' hk, memberList_rot_old hx hmss hk, e1] at this
    exact this

/-- **Rotations keep the runs typed at the lifts of the row**, backwards, at the right lift before them. -/
theorem portsTypedL_rotKW (ν : ℕ → H) : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R₀), Lens segs s →
    TwistOK T X ws addr s.1 s.2 → ∀ ρ : H,
    PortsTypedL T X ws st tw P segs addr ν ρ (rotKW segs e0 addr k s) →
      PortsTypedL T X ws st tw P segs addr ν (rotLiftBack T X ws addr k s.1 ρ) s
  | 0, _, _, _, _, h => h
  | _ + 1, ([], _), _, _, _, h => h
  | k + 1, (p :: row, x), hl, htw, ρ, h =>
      portsTypedL_rot hl htw (portsTypedL_rotKW ν k _ (lens_rotKW segs e0 addr 1 (p :: row, x) hl)
        (twistOK_rotNodeW T X ws segs e0 addr htw) ρ h)

/-- **A tensor product keeps the runs typed at the lifts of the rows**, backwards: the first arm at the left lift of
the row of the second, the members of each arm reading only its variables. -/
theorem portsTypedL_tensor {x y : List (ℕ × Bool) × NodeW R₀} (hlx : x.2.2.1.length = x.1.length) {ν : ℕ → H}
    {ρ : H} (hoy : OutOK X ws addr y.1 y.2) (hvx : MemVarsIn x) (hvy : MemVarsIn y)
    (h : PortsTypedL T X ws st tw P segs addr ν ρ (x.1 ++ y.1, tensorW x.2 y.2)) :
    PortsTypedL T X ws st tw P segs addr ν (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) x ∧
      PortsTypedL T X ws st tw P segs addr ν ρ y := by
  have hlf := CExpr.length_occLifts (outPC T X ws) ((outPC T X ws y.2.1)⁻¹ * ρ) x.2.1
  have hout : outLettersC X ws y.2.1 = rowWordLetters X ws addr y.1 := hoy
  constructor
  · intro k i hidx
    have hk : k < x.1.length := hidx.1
    have hL : ∀ j < (CExpr.varKinds x.2.1).length, leafTwAt T X ws (.tensor x.2.1 y.2.1) ρ j =
        leafTwAt T X ws x.2.1 (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) j := by
      intro j hj
      simp only [leafTwAt, CExpr.occLifts]
      rw [List.getD_append _ _ _ _ (by omega), ← hout]
      rfl
    have := h k i ⟨by simp; omega, by rw [memberList_tensor_left hlx hk]; exact hidx.2⟩
    unfold StRun at this ⊢
    dsimp only at this
    rw [getD_append_left_row hk, portLift_tensor_left T X ws addr _ _ ρ hk, memberList_tensor_left hlx hk,
      show (tensorW x.2 y.2).1 = .tensor x.2.1 y.2.1 from rfl,
      AccTerm.eval_congr_leaves hL ν _ (AccTerm.varsBelow_getD_getD hvx k i)] at this
    exact this
  · intro k i hidx
    have hL : ∀ j < (CExpr.varKinds y.2.1).length,
        leafTwAt T X ws (.tensor x.2.1 y.2.1) ρ (j + (CExpr.varKinds x.2.1).length) =
          leafTwAt T X ws y.2.1 ρ j := by
      intro j _
      simp only [leafTwAt, CExpr.occLifts]
      rw [← hlf, Nat.add_comm, getD_append_length_add]
    have := h (x.1.length + k) i ⟨by simp; exact hidx.1, by rw [memberList_tensor_right hlx]; simpa using hidx.2⟩
    unfold StRun at this ⊢
    dsimp only at this
    rw [getD_append_right_row, portLift_tensor_right, member_tensor_right hlx, AccTerm.eval_shift,
      show (tensorW x.2 y.2).1 = .tensor x.2.1 y.2.1 from rfl,
      AccTerm.eval_congr_leaves hL ν _ (AccTerm.varsBelow_getD_getD hvy k i)] at this
    exact this

include hmate hseg in
/-- **At a cap whose equations the values of the frames solve, the runs of the capped ports are typed at the lifts of
the row** when those of the other ports are Lemmas 14.34 and 14.37: the entering runs of the cap rank by
rank from the leaving runs joined to them, the substitutions of the cap invisible. -/
theorem portsTypedL_capState {p' : ℕ × Bool} {rest : List (ℕ × Bool)} {x : NodeW R₀} {mk : StartMarks}
    (hT : TypedSt T X ws wp st tw P segs addr ent rr ((p'.1, !p'.2) :: p' :: rest) x mk)
    (hlens : List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) ((p'.1, !p'.2) :: p' :: rest) x.2.1)
    (hRk : RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: rest) x)
    (hle : (ent (p'.1, !p'.2)).length = (x.2.1.headD []).length)
    (hmE : ∀ i < (x.2.1.headD []).length,
      (ent p').getD ((x.2.1.headD []).length - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (hmR : ∀ i < (x.2.1.headD []).length, rr p' ((x.2.1.headD []).length - 1 - i) = rr (p'.1, !p'.2) i)
    {ρ : H} (hrd : ReadsAt T X ws st mk x.1 ρ) {ν : ℕ → H}
    (hsol : ∀ q ∈ capFrameEqs (capPairs ent p' x), ν q.1 = q.2.eval (leafTwAt T X ws x.1 ρ) ν)
    (hc : PortsTypedL T X ws st tw P segs addr ν ρ (rest, capNodeW segs e0 addr ent p' rest x)) :
    PortsTypedL T X ws st tw P segs addr ν ρ ((p'.1, !p'.2) :: p' :: rest, x) := by
  obtain ⟨ms0, ms1, mss, hx, h0, h1', -⟩ : ∃ ms0 ms1 mss, x.2.1 = ms0 :: ms1 :: mss ∧
      ms0.length = (portSegsW segs (p'.1, !p'.2)).length ∧ ms1.length = (portSegsW segs p').length ∧
      List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) rest mss := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hlens; cases hlens
    | cons ms0 t =>
        cases t with
        | nil => rw [h'] at hlens; cases hlens with | cons _ b => cases b
        | cons ms1 mss =>
            rw [h'] at hlens
            cases hlens with
            | cons a b => cases b with | cons c d => exact ⟨ms0, ms1, mss, rfl, a, c, d⟩
  have hdualLen : (portSegsW segs (p'.1, !p'.2)).length = (portSegsW segs p').length := by
    rw [portSegsW_dual]
    simp
  have h1 : ms1.length = ms0.length := by rw [h1', ← hdualLen, ← h0]
  have hx0 : x.2.1.headD [] = ms0 := by rw [hx]; rfl
  have hx1 : (x.2.1.drop 1).headD [] = ms1 := by rw [hx]; rfl
  rw [hx0] at hle hmE hmR
  obtain ⟨hPR, hND, -, -⟩ := capPairs_ranked ent rd rankOf rr p' rest x hRk ms0.length (by rw [hx0])
    (by rw [hx1, h1]) hle hmE hmR
  have hsolF : ∀ q ∈ capFrameEqs (framePairs (capPairs ent p' x)), ν q.1 = q.2.eval (leafTwAt T X ws x.1 ρ) ν := by
    rw [← capFrameEqs_framePairs _ _ le_rfl hND]
    exact hsol
  have hinv : ∀ c, (capSubst (capPairs ent p' x) c).eval (leafTwAt T X ws x.1 ρ) ν =
      c.eval (leafTwAt T X ws x.1 ρ) ν := by
    intro c
    rw [capSubst_framePairs _ _ le_rfl hND]
    exact capSubst_solved rankOf (leafTwAt T X ws x.1 ρ) ν _ _ le_rfl hPR hND hsolF c
  obtain ⟨hR, hL, -⟩ := hT ρ (leafTwAt T X ws x.1 ρ) ν (leafAt_leafTwAt x.1 ρ) hrd
  -- the lifts of the two capped ports
  have hκ : rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: rest) ρ 1 =
      wordPerm T.σ (segsLetters X.letterOf P (portSegsW segs (p'.1, !p'.2))) *
        rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: rest) ρ 0 := by
    simp only [rowPortLift, List.drop_zero, List.drop_one, List.tail_cons]
    rw [rowWordLetters_cons X ws addr (p'.1, !p'.2), leftLift_append, ← hseg (p'.1, !p'.2)]
    simp only [leftLift]
    group
  -- the runs of the two capped ports
  have st0 : ∀ i, StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: rest) x ρ (leafTwAt T X ws x.1 ρ) ν 0 i ↔
      SegTyped T X.letterOf st tw P (portSegsW segs (p'.1, !p'.2))
        (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: rest) ρ 0) i
        ((ms0.getD i .one).eval (leafTwAt T X ws x.1 ρ) ν) := by
    intro i
    simp only [StRun, hx, List.getD_cons_zero]
  have st1 : ∀ j, StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: rest) x ρ (leafTwAt T X ws x.1 ρ) ν 1 j ↔
      SegTyped T X.letterOf st tw P (portSegsW segs p')
        (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: rest) ρ 1) j
        ((ms1.getD j .one).eval (leafTwAt T X ws x.1 ρ) ν) := by
    intro j
    simp only [StRun, hx, List.getD_cons_succ, List.getD_cons_zero]
  have pairDual : ∀ i < ms0.length, ∀ hv : H,
      SegTyped T X.letterOf st tw P (portSegsW segs (p'.1, !p'.2))
          (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: rest) ρ 0) i hv ↔
        SegTyped T X.letterOf st tw P (portSegsW segs p')
          (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: rest) ρ 1) (ms0.length - 1 - i) hv := by
    intro i hi hv
    have hj : ms0.length - 1 - i < (portSegsW segs p').length := by omega
    have := segTyped_dual T X.letterOf st tw P hmate (portSegsW segs p')
      (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: rest) ρ 0) hj hv
    rw [← portSegsW_dual, show (portSegsW segs p').length - 1 - (ms0.length - 1 - i) = i by omega] at this
    rw [hκ]
    exact this
  -- the paired runs with a frame agree at the values of the frames
  have agree : ∀ i < ms0.length, (frameOf ((capPairs ent p' x).getD i (.one, .one)).1).isSome →
      ((capPairs ent p' x).getD i (.one, .one)).1.eval (leafTwAt T X ws x.1 ρ) ν =
        ((capPairs ent p' x).getD i (.one, .one)).2.eval (leafTwAt T X ws x.1 ρ) ν := by
    intro i hi hs
    exact capFrameEqs_agree rankOf (leafTwAt T X ws x.1 ρ) ν _ _ le_rfl hPR hND hsolF _
      (List.mem_filter.mpr ⟨capPairs_mem hx h1 hle hi, hs⟩)
  -- the runs of the other ports
  have hout : ∀ k i, RunIdx ((p'.1, !p'.2) :: p' :: rest) x (k + 2) i →
      StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: rest) x ρ (leafTwAt T X ws x.1 ρ) ν (k + 2) i := by
    intro k i hidx
    have hk : k < rest.length := by have := hidx.1; simp at this; omega
    have hidxC : RunIdx rest (capNodeW segs e0 addr ent p' rest x) k i := by
      refine ⟨hk, ?_⟩
      rw [memberList_cap (segs := segs) (e0 := e0) (addr := addr) hx rest k, List.length_map]
      have := hidx.2
      rwa [hx, List.getD_cons_succ, List.getD_cons_succ] at this
    have hc' := hc k i hidxC
    rw [capNodeW_fst', leafTwAt_capNode] at hc'
    exact (stRun_cap_old T X ws st tw P segs e0 addr ent (row := rest) hx ρ (leafTwAt T X ws x.1 ρ) ν ν hinv k i).mp hc'
  -- the entering runs of the cap are typed rank by rank
  have claim : ∀ r, ∀ k i, k < 2 → RunIdx ((p'.1, !p'.2) :: p' :: rest) x k i →
      RunEnt ent ((p'.1, !p'.2) :: p' :: rest) k i → RunFrame x k i →
      runRank rr ((p'.1, !p'.2) :: p' :: rest) k i < r →
        StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: rest) x ρ (leafTwAt T X ws x.1 ρ) ν k i := by
    intro r
    induction r with
    | zero => intro k i _ _ _ _ hrk; omega
    | succ r ih =>
        intro k i hk2 hidx he hf hrk
        by_cases hlt : runRank rr ((p'.1, !p'.2) :: p' :: rest) k i < r
        · exact ih k i hk2 hidx he hf hlt
        · have hrk' : runRank rr ((p'.1, !p'.2) :: p' :: rest) k i = r := by omega
          have hyp : ∀ k' i', RunIdx ((p'.1, !p'.2) :: p' :: rest) x k' i' →
              RunEnt ent ((p'.1, !p'.2) :: p' :: rest) k' i' → RunFrame x k' i' →
              runRank rr ((p'.1, !p'.2) :: p' :: rest) k' i' < r →
                StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: rest) x ρ (leafTwAt T X ws x.1 ρ) ν k' i' := by
            intro k' i' a b c d
            by_cases hk' : k' < 2
            · exact ih k' i' hk' a b c d
            · obtain ⟨m, rfl⟩ : ∃ m, k' = m + 2 := ⟨k' - 2, by omega⟩
              exact hout m i' a
          have hLr := hL r hyp
          interval_cases k
          · -- an entering run of the first port: its pair is the run `n - 1 - i` of the second
            have hi : i < ms0.length := by simpa [RunIdx, hx] using hidx.2
            have heA : (ent (p'.1, !p'.2)).getD i false = true := he
            have hpart := hLr 1 (ms0.length - 1 - i) ⟨by simp, by simp [hx, h1]; omega⟩
              (by simp only [RunEnt, List.getD_cons_succ, List.getD_cons_zero]; rw [hmE i hi, heA]; simp)
              (by simp only [runRank, List.getD_cons_succ, List.getD_cons_zero]; rw [hmR i hi]
                  simp only [runRank, List.getD_cons_zero] at hrk'; omega)
            have hq := capPairs_getD hx h1 hle hi
            rw [heA] at hq
            simp only [↓reduceIte] at hq
            have hs : (frameOf ((capPairs ent p' x).getD i (.one, .one)).1).isSome := by
              rw [hq]
              simpa [RunFrame, hx] using hf
            have heq := agree i hi hs
            rw [hq] at heq
            rw [st0, pairDual i hi, heq]
            exact (st1 _).mp hpart
          · -- an entering run of the second port: its pair is the run `n - 1 - i` of the first
            have hi : i < ms0.length := by have := hidx.2; simp [hx] at this; omega
            set i₀ := ms0.length - 1 - i with hi₀
            have hi₀l : i₀ < ms0.length := by omega
            have hback : ms0.length - 1 - i₀ = i := by omega
            have heB : (ent p').getD i false = true := he
            have heA : (ent (p'.1, !p'.2)).getD i₀ false = false := by
              have := hmE i₀ hi₀l
              rw [hback, heB] at this
              cases hA : (ent (p'.1, !p'.2)).getD i₀ false
              · rfl
              · rw [hA] at this; simp at this
            have hpart := hLr 0 i₀ ⟨by simp, by simpa [hx] using hi₀l⟩
              (by simp only [RunEnt, List.getD_cons_zero]; rw [heA]; simp)
              (by simp only [runRank, List.getD_cons_zero]; rw [← hmR i₀ hi₀l, hback]
                  simp only [runRank, List.getD_cons_succ, List.getD_cons_zero] at hrk'; omega)
            have hq := capPairs_getD hx h1 hle hi₀l
            rw [heA, hback] at hq
            simp only [Bool.false_eq_true, ↓reduceIte] at hq
            have hs : (frameOf ((capPairs ent p' x).getD i₀ (.one, .one)).1).isSome := by
              rw [hq]
              simpa [RunFrame, hx] using hf
            have heq := agree i₀ hi₀l hs
            rw [hq] at heq
            rw [st1, ← hback, ← pairDual i₀ hi₀l, hback, heq]
            exact (st0 _).mp hpart
  have hallEnt : ∀ k i, RunIdx ((p'.1, !p'.2) :: p' :: rest) x k i →
      RunEnt ent ((p'.1, !p'.2) :: p' :: rest) k i → RunFrame x k i →
        StRun T X ws st tw P segs addr ((p'.1, !p'.2) :: p' :: rest) x ρ (leafTwAt T X ws x.1 ρ) ν k i := by
    intro k i a b c
    by_cases hk : k < 2
    · exact claim (runRank rr ((p'.1, !p'.2) :: p' :: rest) k i + 1) k i hk a b c (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      exact hout m i a
  intro k i hidx
  by_cases he : RunEnt ent ((p'.1, !p'.2) :: p' :: rest) k i
  · by_cases hf : RunFrame x k i
    · exact hallEnt k i hidx he hf
    · exact hR k i hidx he hf
  · exact hL (runRank rr ((p'.1, !p'.2) :: p' :: rest) k i) (fun k' i' a' b' c' _ => hallEnt k' i' a' b' c') k i
      hidx he le_rfl

include hmate hseg mE mR entLen in
/-- **At the cap of a ranked marked state in order whose first two ports are the two ends of a ribbon, the runs of
the state are typed at the lifts of its row** when those of the capped state are and the values of the frames solve
the equations of the cap at the leaves of the state. -/
theorem portsTypedL_capRotated {e : ℕ} {b : Bool} {t : List (ℕ × Bool) × (NodeW R₀ × StartMarks)}
    (hrow : t.1 = (e, b) :: (e, !b) :: t.1.drop 2) (ht : ElimInv T X ws wp st tw P segs addr ent rr t)
    (hrk : RankInv ent rd rankOf rr t.1 t.2.1) {ρ : H}
    (hrd : ReadsAt T X ws st t.2.2 t.2.1.1 ρ) {ν : ℕ → H}
    (hsol : ∀ q ∈ capFrameEqs (capPairs ent (e, !b) t.2.1), ν q.1 = q.2.eval (leafTwAt T X ws t.2.1.1 ρ) ν)
    (hc : PortsTypedL T X ws st tw P segs addr ν ρ
      (t.1.drop 2, capNodeW segs e0 addr ent (e, !b) (t.1.drop 2) t.2.1)) :
    PortsTypedL T X ws st tw P segs addr ν ρ (mapSnd Prod.fst t) := by
  obtain ⟨hS, -⟩ := ht
  have hrow' : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [Bool.not_not]
    exact hrow
  set rest := t.1.drop 2 with hrest
  have hl := hS.2.2.2.2.1
  unfold Lens at hl
  have hl' : List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
      (((e, !b).1, !(e, !b).2) :: (e, !b) :: rest) t.2.1.2.1 := by
    rw [← hrow']
    exact hl
  have hl0 : (t.2.1.2.1.headD []).length = (segs e).length := by
    cases h' : t.2.1.2.1 with
    | nil => rw [h'] at hl'; cases hl'
    | cons a u => rw [h'] at hl'; cases hl' with | cons c _ => exact c
  have hT : TypedSt T X ws wp st tw P segs addr ent rr (((e, !b).1, !(e, !b).2) :: (e, !b) :: rest) t.2.1 t.2.2 := by
    rw [← hrow']
    exact hS.1
  have hrk' : RankInv ent rd rankOf rr (((e, !b).1, !(e, !b).2) :: (e, !b) :: rest) t.2.1 := by
    rw [← hrow']
    exact hrk
  have := portsTypedL_capState hmate hseg rd rankOf hT ((lens_iff segs _ _).mpr hl') hrk' (by rw [entLen, hl0])
    (fun i hi => by rw [hl0] at hi ⊢; exact mE e (!b) i hi) (fun i hi => by rw [hl0] at hi ⊢; exact mR e (!b) i hi)
    hrd hsol hc
  show PortsTypedL T X ws st tw P segs addr ν ρ (t.1, t.2.1)
  rw [hrow']
  exact this

/-! ## The lifts of the elimination -/

variable (T X ws segs e0 addr ent) in
/-- The right lift of the tensor state of the fusion of `x` and `y` along `p`, from the lifts `lam` after the step:
before the rotation leading to the cap state. -/
def fuseLiftBack (lam : List (ℕ × Bool) → H) (p : ℕ × Bool) (x y : List (ℕ × Bool) × NodeW R₀) : H :=
  rotLiftBack T X ws addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
    ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1)
    (lam (fuseNodesW segs e0 addr ent p.1 p.2 x y).1)

variable (T X ws segs e0 addr ent) in
/-- **The lifts of the nodes before one step of the elimination** Lemma 13.25, keyed by their rows, from the lifts
`lam` of the nodes after it: the two fused nodes, or the looped node, at the right lifts before the rotations, the
tensor product and the cap of the step; every other node at its lift after the step. -/
def stepLiftBack (lam : List (ℕ × Bool) → H) (nodes : List (List (ℕ × Bool) × NodeW R₀)) :
    List (ℕ × Bool) → H :=
  match fuseSplit nodes with
  | some (p, x, y, _) => fun r =>
      if r = x.1 then rotLiftBack T X ws addr (x.1.idxOf (p.1, p.2) + 1) x.1
          (leftLift T.σ (rowWordLetters X ws addr (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1)
            (fuseLiftBack T X ws segs e0 addr ent lam p x y))
      else if r = y.1 then rotLiftBack T X ws addr (y.1.idxOf (p.1, !p.2)) y.1
          (fuseLiftBack T X ws segs e0 addr ent lam p x y)
      else lam r
  | none =>
      match capSplit nodes with
      | some (p, x, _) => fun r =>
          if r = x.1 then
            rotLiftBack T X ws addr (x.1.idxOf (p.1, p.2)) x.1 (lam (capLoopW segs e0 addr ent p.1 p.2 x).1)
          else lam r
      | none => lam

variable (segs e0 addr ent) in
/-- **The lift of the cap state of one step of the elimination**: the lift of the node it produces. -/
def stepCapLift (lam : List (ℕ × Bool) → H) (nodes : List (List (ℕ × Bool) × NodeW R₀)) : H :=
  match fuseSplit nodes with
  | some (p, x, y, _) => lam (fuseNodesW segs e0 addr ent p.1 p.2 x y).1
  | none =>
      match capSplit nodes with
      | some (p, x, _) => lam (capLoopW segs e0 addr ent p.1 p.2 x).1
      | none => 1

variable (T X ws segs e0 addr ent) in
/-- **The leaves of the cap state of one step of the elimination** at its lift. -/
def stepLeafAt (lam : List (ℕ × Bool) → H) (nodes : List (List (ℕ × Bool) × NodeW R₀)) : ℕ → H :=
  match fuseSplit nodes with
  | some (p, x, y, _) =>
      leafTwAt T X ws
        (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
          ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
            tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2
              (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2)).2.1
        (lam (fuseNodesW segs e0 addr ent p.1 p.2 x y).1)
  | none =>
      match capSplit nodes with
      | some (p, x, _) =>
          leafTwAt T X ws (rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x).2.1
            (lam (capLoopW segs e0 addr ent p.1 p.2 x).1)
      | none => fun _ => 1

variable (T X ws segs e0 addr ent) in
/-- **The lifts of the elimination** Lemma 13.25, keyed by rows: after `k` steps every node at the lift one (the
closure reads its starts at the lift one), and before them the lifts pulled back step by step. -/
def elimLift : ℕ → List (List (ℕ × Bool) × NodeW R₀) → List (ℕ × Bool) → H
  | 0, _ => fun _ => 1
  | k + 1, nodes => stepLiftBack T X ws segs e0 addr ent (elimLift k (elimStepW segs e0 addr ent nodes)) nodes

variable (T X ws segs e0 addr ent) in
/-- **The leaves of the cap states of the elimination**, step by step: the leaves of the cap state of the step with
`k` steps left after it, at the lift of the elimination. -/
def elimLeaf (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R₀)) : ℕ → H :=
  stepLeafAt T X ws segs e0 addr ent (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent nodes)) nodes

variable (T X ws st tw P segs e0 addr ent) in
/-- **The runs of the cap state of one step of the elimination are typed at the lifts of its row**, at the lift of
the cap state. -/
def CapPortsStepL (ν : ℕ → H) (lam : List (ℕ × Bool) → H) (nodes : List (List (ℕ × Bool) × NodeW R₀)) : Prop :=
  match fuseSplit nodes with
  | some (p, x, y, _) =>
      PortsTypedL T X ws st tw P segs addr ν (lam (fuseNodesW segs e0 addr ent p.1 p.2 x y).1)
        (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
          ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
            tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2
              (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2))
  | none =>
      match capSplit nodes with
      | some (p, x, _) => PortsTypedL T X ws st tw P segs addr ν (lam (capLoopW segs e0 addr ent p.1 p.2 x).1)
          (rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x)
      | none => True

variable (T X ws st tw P segs e0 addr ent) in
/-- **The runs of the cap states of the first `k` steps of the elimination are typed at the lifts of their rows**,
at the lifts of the elimination. -/
def CapPortsAllL (ν : ℕ → H) : ℕ → List (List (ℕ × Bool) × NodeW R₀) → Prop
  | 0, _ => True
  | k + 1, nodes => CapPortsStepL T X ws st tw P segs e0 addr ent ν
      (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent nodes)) nodes ∧
    CapPortsAllL ν k (elimStepW segs e0 addr ent nodes)

/-- **One step of the elimination keeps the ports of the nodes distinct.** -/
theorem portsNodup_elimStepW (nodes : List (List (ℕ × Bool) × NodeW R₀)) (h : (nodes.flatMap Prod.fst).Nodup) :
    ((elimStepW segs e0 addr ent nodes).flatMap Prod.fst).Nodup := by
  unfold elimStepW
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      have h' : (x.1 ++ rest.flatMap Prod.fst).Nodup := by
        simpa [List.flatMap_cons] using h.perm (perm.flatMap_right Prod.fst)
      have hp : (rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x).1.Perm x.1 := by
        rw [rotKW_fst]
        exact List.rotate_perm _ _
      rw [List.flatMap_cons]
      exact (((hp.append_right _).nodup_iff).mpr h').sublist ((List.drop_sublist 2 _).append_right _)
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    have h' : (x.1 ++ (y.1 ++ rest.flatMap Prod.fst)).Nodup := by
      simpa [List.flatMap_cons] using h.perm (perm.flatMap_right Prod.fst)
    have hp : (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
        ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
          tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2
            (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2)).1.Perm (x.1 ++ y.1) := by
      rw [rotKW_fst, rotKW_fst, rotKW_fst]
      exact (List.rotate_perm _ _).trans ((List.rotate_perm _ _).append (List.rotate_perm _ _))
    rw [List.flatMap_cons, ← List.append_assoc] at *
    exact (((hp.append_right _).nodup_iff).mpr h').sublist ((List.drop_sublist 2 _).append_right _)

include empty in
/-- **The start readers of the closure at the lift one are the start readers of its nodes at the lift one**, every
row empty. -/
theorem readsAt_close : ∀ nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)),
    (∀ s ∈ nodes, StOK T X ws wp st tw P segs addr ent rr s) → (∀ s ∈ nodes, s.1 = []) →
    ReadsAt T X ws st (closeNodesM e0 nodes).2 (closeNodesM e0 nodes).1.1 1 →
      ∀ s ∈ nodes, ReadsAt T X ws st s.2.2 s.2.1.1 1
  | [], _, _, _, s, hs => absurd hs List.not_mem_nil
  | x :: rest, hS, hrows, hR, s, hs => by
      have hc := stOK_closeNodesM empty rest fun s hs => hS s (List.mem_cons_of_mem _ hs)
      have hnil : rest.flatMap Prod.fst = [] :=
        List.flatMap_eq_nil_iff.mpr fun s hs => hrows s (List.mem_cons_of_mem _ hs)
      have hout : outLettersC X ws (closeNodesM e0 rest).1.1 = [] := by
        rw [hc.2.2.1, hnil]
        rfl
      have hr := readsAt_tensor hR
      rw [hout] at hr
      rcases List.mem_cons.mp hs with rfl | hs
      · simpa [leftLift] using hr.1
      · exact readsAt_close rest (fun s hs => hS s (List.mem_cons_of_mem _ hs))
          (fun s hs => hrows s (List.mem_cons_of_mem _ hs)) hr.2 s hs

/-! ## The steps of the elimination -/

include hmate hseg empty in
/-- **The cap state of a loop of a ranked marked state in order**: in order, ranked, its first two ports the two ends
of the ribbon. -/
theorem loop_capState (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × (NodeW R₀ × StartMarks)} {R' : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: R')
    (hx : ElimInv T X ws wp st tw P segs addr ent rr x) (rx : RankInv ent rd rankOf rr x.1 x.2.1) :
    ElimInv T X ws wp st tw P segs addr ent rr (rotKM segs e0 addr (x.1.idxOf (e, b)) x) ∧
      RankInv ent rd rankOf rr (rotKM segs e0 addr (x.1.idxOf (e, b)) x).1
        (rotKM segs e0 addr (x.1.idxOf (e, b)) x).2.1 ∧
      (rotKM segs e0 addr (x.1.idxOf (e, b)) x).1 =
        (e, b) :: (e, !b) :: (rotKM segs e0 addr (x.1.idxOf (e, b)) x).1.drop 2 := by
  refine ⟨elimInv_rotKM hmate hseg empty _ x hx, (rankInv_rotKM _ x hx.1.2.2.2.2.1 rx).1, ?_⟩
  rw [rotKM_fst', hadj]
  rfl

include hmate hseg empty in
/-- **The two rotated nodes of a fusion and their tensor product are in order for the typing at the twists of the
frames.** -/
theorem fuse_parts (e : ℕ) (b : Bool) {x y x' y' : List (ℕ × Bool) × (NodeW R₀ × StartMarks)}
    (hx : ElimInv T X ws wp st tw P segs addr ent rr x) (hy : ElimInv T X ws wp st tw P segs addr ent rr y)
    (hx' : x' = rotKM segs e0 addr (x.1.idxOf (e, b) + 1) x) (hy' : y' = rotKM segs e0 addr (y.1.idxOf (e, !b)) y) :
    ElimInv T X ws wp st tw P segs addr ent rr x' ∧ ElimInv T X ws wp st tw P segs addr ent rr y' ∧
      ElimInv T X ws wp st tw P segs addr ent rr
        (x'.1 ++ y'.1, (tensorW x'.2.1 y'.2.1, tensorMarks x'.2.1.1 x'.2.2 y'.2.2)) := by
  have ix : ElimInv T X ws wp st tw P segs addr ent rr x' := hx' ▸ elimInv_rotKM hmate hseg empty _ x hx
  have iy : ElimInv T X ws wp st tw P segs addr ent rr y' := hy' ▸ elimInv_rotKM hmate hseg empty _ y hy
  exact ⟨ix, iy, elimInv_tensor ix iy⟩

include hmate hseg empty in
/-- **The cap state of a fusion of two ranked marked states in order with disjoint entering frames**: in order,
ranked, its first two ports the two ends of the ribbon. -/
theorem fuse_capState (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × (NodeW R₀ × StartMarks)}
    (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1)
    (hx : ElimInv T X ws wp st tw P segs addr ent rr x) (hy : ElimInv T X ws wp st tw P segs addr ent rr y)
    (rx : RankInv ent rd rankOf rr x.1 x.2.1) (ry : RankInv ent rd rankOf rr y.1 y.2.1)
    (dj : ∀ j ∈ rowFrames ent x.1 x.2.1.2.1, j ∉ rowFrames ent y.1 y.2.1.2.1)
    {t : List (ℕ × Bool) × (NodeW R₀ × StartMarks)}
    (ht : t = rotKM segs e0 addr ((rotKM segs e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1)
      ((rotKM segs e0 addr (x.1.idxOf (e, b) + 1) x).1 ++ (rotKM segs e0 addr (y.1.idxOf (e, !b)) y).1,
        (tensorW (rotKM segs e0 addr (x.1.idxOf (e, b) + 1) x).2.1 (rotKM segs e0 addr (y.1.idxOf (e, !b)) y).2.1,
          tensorMarks (rotKM segs e0 addr (x.1.idxOf (e, b) + 1) x).2.1.1
            (rotKM segs e0 addr (x.1.idxOf (e, b) + 1) x).2.2 (rotKM segs e0 addr (y.1.idxOf (e, !b)) y).2.2))) :
    ElimInv T X ws wp st tw P segs addr ent rr t ∧ RankInv ent rd rankOf rr t.1 t.2.1 ∧
      t.1 = (e, b) :: (e, !b) :: t.1.drop 2 := by
  set x' := rotKM segs e0 addr (x.1.idxOf (e, b) + 1) x with hx'
  set y' := rotKM segs e0 addr (y.1.idxOf (e, !b)) y with hy'
  set u : List (ℕ × Bool) × (NodeW R₀ × StartMarks) :=
    (x'.1 ++ y'.1, (tensorW x'.2.1 y'.2.1, tensorMarks x'.2.1.1 x'.2.2 y'.2.2)) with hu
  obtain ⟨-, -, iu⟩ := fuse_parts hmate hseg empty e b hx hy hx' hy'
  have it := elimInv_rotKM hmate hseg empty (x'.1.length - 1) u iu
  obtain ⟨rx', fx'⟩ := rankInv_rotKM (x.1.idxOf (e, b) + 1) x hx.1.2.2.2.2.1 rx
  obtain ⟨ry', fy'⟩ := rankInv_rotKM (y.1.idxOf (e, !b)) y hy.1.2.2.2.2.1 ry
  have ru : RankInv ent rd rankOf rr u.1 u.2.1 :=
    rankInv_tensorW ent rd rankOf rr rx' ry' fun a ha hb => dj a (fx' a ha) (fy' a hb)
  obtain ⟨rt, -⟩ := rankInv_rotKM (x'.1.length - 1) u iu.1.2.2.2.2.1 ru
  have hrow0 : (rotKM segs e0 addr (x'.1.length - 1) u).1 = (e, b) :: (e, !b) ::
      ((y.1.drop (y.1.idxOf (e, !b) + 1) ++ y.1.take (y.1.idxOf (e, !b))) ++
        (x.1.drop (x.1.idxOf (e, b) + 1) ++ x.1.take (x.1.idxOf (e, b)))) := by
    rw [rotKM_fst', hu, hx', hy', rotKM_fst', rotKM_fst']
    exact fuse_row hex hey
  subst ht
  exact ⟨it, rt, by rw [hrow0]; rfl⟩

include hmate hseg empty mE mR entLen in
/-- **One step of the elimination keeps ranked marked states in order for the typing at the twists of the
frames.** -/
theorem elimInv_elimStepM (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)))
    (hN : NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)))
    (hI : ∀ s ∈ nodes, ElimInv T X ws wp st tw P segs addr ent rr s) :
    ∀ s ∈ elimStepM segs ent e0 addr nodes, ElimInv T X ws wp st tw P segs addr ent rr s := by
  obtain ⟨hn, hnd⟩ := hN
  have hrank : ∀ s ∈ nodes, RankInv ent rd rankOf rr s.1 s.2.1 := fun s hs =>
    (hn (mapSnd Prod.fst s) (List.mem_map_of_mem hs)).2
  unfold elimStepM
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact hI
    · obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
      obtain ⟨it, rt, hrow⟩ := loop_capState hmate hseg empty rd rankOf p.1 p.2 hR' (hI x hxm) (hrank x hxm)
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact elimInv_cap hmate hseg empty rd rankOf mE mR entLen hrow it rt
      · exact hI s (perm.symm.subset (List.mem_cons_of_mem _ hs))
  · obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
    have hym : y ∈ nodes := perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have perm' := perm.map (mapSnd Prod.fst)
    have hnd' : (allFrames ent ((x :: y :: rest).map (mapSnd Prod.fst))).Nodup :=
      (List.Perm.flatMap_right (fun s : List (ℕ × Bool) × NodeW R₀ => rowFrames ent s.1 s.2.2.1) perm').nodup_iff.mp
        hnd
    simp only [allFrames, List.map_cons, List.flatMap_cons] at hnd'
    have dxy : ∀ j ∈ rowFrames ent x.1 x.2.1.2.1, j ∉ rowFrames ent y.1 y.2.1.2.1 := fun j hj hj' =>
      (List.nodup_append.mp hnd').2.2 j hj j (List.mem_append_left _ hj') rfl
    obtain ⟨it, rt, hrow⟩ := fuse_capState hmate hseg empty rd rankOf p.1 p.2 hp hq (hI x hxm) (hI y hym)
      (hrank x hxm) (hrank y hym) dxy rfl
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact elimInv_cap hmate hseg empty rd rankOf mE mR entLen hrow it rt
    · exact hI s (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))

include hmate hseg empty mE mR entLen in
/-- **The elimination keeps ranked marked states in order for the typing at the twists of the frames.** -/
theorem elimInv_eliminateM : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks))),
    NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)) →
    (∀ s ∈ nodes, ElimInv T X ws wp st tw P segs addr ent rr s) →
      ∀ s ∈ eliminateM segs ent e0 addr k nodes, ElimInv T X ws wp st tw P segs addr ent rr s
  | 0, _, _, hI => hI
  | k + 1, nodes, hN, hI => by
      have hN' : NInv ent rd rankOf rr segs ((elimStepM segs ent e0 addr nodes).map (mapSnd Prod.fst)) := by
        rw [elimStepM_map]
        exact (nInv_elimStepW ent rd rankOf rr segs e0 addr mE mR entLen _ hN).2
      exact elimInv_eliminateM k _ hN' (elimInv_elimStepM hmate hseg empty rd rankOf mE mR entLen nodes hN hI)

/-- Mapping the second components keeps the flattened rows. -/
theorem flatMap_fst_mapSnd {α β : Type} (f : α → β) :
    ∀ l : List (List (ℕ × Bool) × α), (l.map (mapSnd f)).flatMap Prod.fst = l.flatMap Prod.fst
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.flatMap_cons, flatMap_fst_mapSnd f l]

/-- A port of a node is no port of another node, the ports of the nodes distinct. -/
theorem row_ne_of_nodup {α : Type} {x : List (ℕ × Bool) × α} {rest : List (List (ℕ × Bool) × α)} {q : ℕ × Bool}
    (h : (x.1 ++ rest.flatMap Prod.fst).Nodup) (hq : q ∈ x.1) {s : List (ℕ × Bool) × α} (hs : s ∈ rest) :
    s.1 ≠ x.1 := by
  intro he
  exact (List.nodup_append.mp h).2.2 q hq q (List.mem_flatMap.mpr ⟨s, hs, he ▸ hq⟩) rfl

include hmate hseg empty mE mR entLen in
/-- **One step of the elimination keeps the runs typed at the lifts of the rows and the start readers**, backwards
Lemma 13.25: when the values of the frames solve the equations of the step at the leaves of its cap state, the runs
and the start readers of the nodes after the step at their lifts `lam` give those of the nodes before it at their
lifts pulled back, and the runs of the cap state of the step are typed at its lift. -/
theorem portsTypedL_elimStepM (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)))
    (hN : NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)))
    (hI : ∀ s ∈ nodes, ElimInv T X ws wp st tw P segs addr ent rr s) (hpn : (nodes.flatMap Prod.fst).Nodup)
    (lam : List (ℕ × Bool) → H) {ν : ℕ → H}
    (hsol : ∀ q ∈ withLeaf (stepLeafAt T X ws segs e0 addr ent lam (nodes.map (mapSnd Prod.fst)))
      (stepFrameEqs segs e0 addr ent (nodes.map (mapSnd Prod.fst))), ν q.1 = q.2.1.eval q.2.2 ν)
    (hA : ∀ s ∈ elimStepM segs ent e0 addr nodes,
      PortsTypedL T X ws st tw P segs addr ν (lam s.1) (mapSnd Prod.fst s) ∧
        ReadsAt T X ws st s.2.2 s.2.1.1 (lam s.1)) :
    (∀ s ∈ nodes,
      PortsTypedL T X ws st tw P segs addr ν
          (stepLiftBack T X ws segs e0 addr ent lam (nodes.map (mapSnd Prod.fst)) s.1) (mapSnd Prod.fst s) ∧
        ReadsAt T X ws st s.2.2 s.2.1.1
          (stepLiftBack T X ws segs e0 addr ent lam (nodes.map (mapSnd Prod.fst)) s.1)) ∧
      CapPortsStepL T X ws st tw P segs e0 addr ent ν lam (nodes.map (mapSnd Prod.fst)) := by
  obtain ⟨hn, hnd⟩ := hN
  have hrank : ∀ s ∈ nodes, RankInv ent rd rankOf rr s.1 s.2.1 := fun s hs =>
    (hn (mapSnd Prod.fst s) (List.mem_map_of_mem hs)).2
  have hsol' := solves_of_withLeaf hsol
  clear hsol
  revert hsol' hA
  unfold stepLeafAt stepFrameEqs elimStepM CapPortsStepL stepLiftBack
  rw [fuseSplit_mapSnd, capSplit_mapSnd]
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · intro hA _
      exact ⟨hA, trivial⟩
    · intro hA hsol
      dsimp only [Option.map_some, Option.map_none] at hsol hA ⊢
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
      have hpn' : (x.1 ++ rest.flatMap Prod.fst).Nodup := by
        simpa [List.flatMap_cons] using hpn.perm (perm.flatMap_right Prod.fst)
      obtain ⟨it, rt, hrow⟩ := loop_capState hmate hseg empty rd rankOf p.1 p.2 hR' (hI x hxm) (hrank x hxm)
      set t := rotKM segs e0 addr (x.1.idxOf (p.1, p.2)) x with ht
      have hcM : (capLoopW segs e0 addr ent p.1 p.2 (mapSnd Prod.fst x)).1 =
          (capLoopM segs ent e0 addr p.1 p.2 x).1 := by
        rw [← capLoopM_map]
      rw [hcM] at hsol
      have hh := hA _ List.mem_cons_self
      have hrdT := readsAt_capNodeW hh.2
      have hcT := portsTypedL_capRotated hmate hseg rd rankOf mE mR entLen hrow it rt hrdT
        (by rw [ht, rotKM_snd]; exact hsol) hh.1
      rw [ht, rotKM_map] at hcT
      rw [hcM]
      refine ⟨fun s hs => ?_, hcT⟩
      rcases List.mem_cons.mp (perm.subset hs) with h | hs'
      · subst h
        simp only [↓reduceIte]
        exact ⟨portsTypedL_rotKW (e0 := e0) ν _ _ (hI s hxm).1.2.2.2.2.1 (hI s hxm).1.2.1 _ hcT,
          readsAt_rotKM _ s _ hrdT⟩
      · simp only [row_ne_of_nodup hpn' hp hs', ↓reduceIte]
        exact hA s (List.mem_cons_of_mem _ hs')
  · intro hA hsol
    dsimp only [Option.map_some, Option.map_none] at hsol hA ⊢
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
    have hym : y ∈ nodes := perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have hpn' : (x.1 ++ (y.1 ++ rest.flatMap Prod.fst)).Nodup := by
      simpa [List.flatMap_cons] using hpn.perm (perm.flatMap_right Prod.fst)
    have hyx : y.1 ≠ x.1 := by
      intro he
      exact (List.nodup_append.mp hpn').2.2 p hp p (List.mem_append_left _ (he ▸ hp)) rfl
    have hpn'' : (y.1 ++ rest.flatMap Prod.fst).Nodup := (List.nodup_append.mp hpn').2.1
    have hpnx : (x.1 ++ rest.flatMap Prod.fst).Nodup :=
      hpn'.sublist ((List.sublist_append_right _ _).append_left _)
    have perm' := perm.map (mapSnd Prod.fst)
    have hnd' : (allFrames ent ((x :: y :: rest).map (mapSnd Prod.fst))).Nodup :=
      (List.Perm.flatMap_right (fun s : List (ℕ × Bool) × NodeW R₀ => rowFrames ent s.1 s.2.2.1) perm').nodup_iff.mp
        hnd
    simp only [allFrames, List.map_cons, List.flatMap_cons] at hnd'
    have dxy : ∀ j ∈ rowFrames ent x.1 x.2.1.2.1, j ∉ rowFrames ent y.1 y.2.1.2.1 := fun j hj hj' =>
      (List.nodup_append.mp hnd').2.2 j hj j (List.mem_append_left _ hj') rfl
    obtain ⟨it, rt, hrow⟩ := fuse_capState hmate hseg empty rd rankOf p.1 p.2 hp hq (hI x hxm) (hI y hym)
      (hrank x hxm) (hrank y hym) dxy rfl
    obtain ⟨ix, iy, iu⟩ := fuse_parts hmate hseg empty p.1 p.2 (hI x hxm) (hI y hym) rfl rfl
    set x' := rotKM segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x with hx'
    set y' := rotKM segs e0 addr (y.1.idxOf (p.1, !p.2)) y with hy'
    set u : List (ℕ × Bool) × (NodeW R₀ × StartMarks) :=
      (x'.1 ++ y'.1, (tensorW x'.2.1 y'.2.1, tensorMarks x'.2.1.1 x'.2.2 y'.2.2)) with hu
    set t := rotKM segs e0 addr (x'.1.length - 1) u with ht
    have hx'1 : x'.1 = (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) (mapSnd Prod.fst x)).1 := rotKM_fst _ _ _ _ _
    have hy'1 : y'.1 = (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) (mapSnd Prod.fst y)).1 := rotKM_fst _ _ _ _ _
    have hWt : mapSnd Prod.fst t =
        rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) (mapSnd Prod.fst x)).1.length - 1)
          ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) (mapSnd Prod.fst x)).1 ++
              (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) (mapSnd Prod.fst y)).1,
            tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) (mapSnd Prod.fst x)).2
              (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) (mapSnd Prod.fst y)).2) := by
      rw [ht, rotKM_map]
      show rotKW segs e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2.1 y'.2.1) = _
      rw [hx', hy', rotKM_fst, rotKM_fst, rotKM_snd, rotKM_snd]
    have e1 : t.1 = (mapSnd Prod.fst t).1 := rfl
    have e2 : t.2.1 = (mapSnd Prod.fst t).2 := rfl
    have hfM : (fuseNodesW segs e0 addr ent p.1 p.2 (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1 =
        (fuseNodesM segs ent e0 addr p.1 p.2 x y).1 := by
      rw [← fuseNodesM_map]
    rw [hfM] at hsol
    have hh := hA _ List.mem_cons_self
    have hrdT := readsAt_capNodeW hh.2
    have hcT := portsTypedL_capRotated hmate hseg rd rankOf mE mR entLen hrow it rt hrdT
      (by rw [e2, hWt]; exact hsol) hh.1
    have hcU : PortsTypedL T X ws st tw P segs addr ν
        (rotLiftBack T X ws addr (x'.1.length - 1) u.1 (lam (fuseNodesM segs ent e0 addr p.1 p.2 x y).1))
        (mapSnd Prod.fst u) := by
      refine portsTypedL_rotKW (e0 := e0) ν _ _ (lens_tensor segs ix.1.2.2.2.2.1 iy.1.2.2.2.2.1) iu.1.2.1 _ ?_
      have h' := hcT
      rw [ht, rotKM_map] at h'
      exact h'
    have hRu := readsAt_rotKM _ u _ hrdT
    have hRxy := readsAt_tensor hRu
    have hout : outLettersC X ws y'.2.1.1 = rowWordLetters X ws addr y'.1 := iy.1.2.2.1
    rw [hout] at hRxy
    obtain ⟨hX', hY'⟩ := portsTypedL_tensor (x := mapSnd Prod.fst x') (y := mapSnd Prod.fst y')
      ix.1.2.2.2.2.1.length_eq.symm iy.1.2.2.1 ix.2 iy.2 hcU
    have hX := portsTypedL_rotKW (e0 := e0) ν _ _ (hI x hxm).1.2.2.2.2.1 (hI x hxm).1.2.1 _
      (by have h' := hX'; rw [hx', rotKM_map segs e0 addr _ x] at h'; exact h')
    have hY := portsTypedL_rotKW (e0 := e0) ν _ _ (hI y hym).1.2.2.2.2.1 (hI y hym).1.2.1 _
      (by have h' := hY'; rw [hy', rotKM_map segs e0 addr _ y] at h'; exact h')
    have hRx := readsAt_rotKM _ x _ hRxy.1
    have hRy := readsAt_rotKM _ y _ hRxy.2
    have hfl : fuseLiftBack T X ws segs e0 addr ent lam p (mapSnd Prod.fst x) (mapSnd Prod.fst y) =
        rotLiftBack T X ws addr (x'.1.length - 1) u.1 (lam (fuseNodesM segs ent e0 addr p.1 p.2 x y).1) := by
      simp only [fuseLiftBack, hfM, hx'1, hy'1, hu]
    refine ⟨fun s hs => ?_, by rw [hfM, ← hWt]; exact hcT⟩
    rcases List.mem_cons.mp (perm.subset hs) with h | hs'
    · subst h
      simp only [↓reduceIte]
      rw [hfl, ← hy'1]
      exact ⟨hX, hRx⟩
    · rcases List.mem_cons.mp hs' with h | hs''
      · subst h
        simp only [hyx, ↓reduceIte]
        rw [hfl]
        exact ⟨hY, hRy⟩
      · simp only [row_ne_of_nodup hpnx hp hs'', row_ne_of_nodup hpn'' hq hs'', ↓reduceIte]
        exact hA s (List.mem_cons_of_mem _ hs'')

include hmate hseg empty mE mR entLen in
/-- **Every run of every node and of every cap state of an elimination of ranked marked nodes in order is typed at
the lifts of its row at the lifts of the elimination** Lemmas 13.25, 14.34 and 14.37, at values of the frames
solving the equations of the elimination at the leaves of its cap states, when the start readers of the nodes at the
end are read at the lift one and the ports of the nodes are distinct. -/
theorem portsTypedL_eliminateM (ν : ℕ → H) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks))),
    NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)) →
    (∀ s ∈ nodes, ElimInv T X ws wp st tw P segs addr ent rr s) → (nodes.flatMap Prod.fst).Nodup →
    (∀ s ∈ eliminateM segs ent e0 addr k nodes, s.1 = [] ∧ ReadsAt T X ws st s.2.2 s.2.1.1 1) →
    (∀ q ∈ elimFrameEqsV segs e0 addr ent (elimLeaf T X ws segs e0 addr ent) k (nodes.map (mapSnd Prod.fst)),
      ν q.1 = q.2.1.eval q.2.2 ν) →
      (∀ s ∈ nodes,
        PortsTypedL T X ws st tw P segs addr ν
            (elimLift T X ws segs e0 addr ent k (nodes.map (mapSnd Prod.fst)) s.1) (mapSnd Prod.fst s) ∧
          ReadsAt T X ws st s.2.2 s.2.1.1 (elimLift T X ws segs e0 addr ent k (nodes.map (mapSnd Prod.fst)) s.1)) ∧
        CapPortsAllL T X ws st tw P segs e0 addr ent ν k (nodes.map (mapSnd Prod.fst))
  | 0, nodes, _, _, _, hend, _ =>
      ⟨fun s hs => ⟨fun k i hidx => absurd hidx.1 (by simp [(hend s hs).1]), (hend s hs).2⟩, trivial⟩
  | k + 1, nodes, hN, hI, hpn, hend, hsol => by
      have hN' : NInv ent rd rankOf rr segs ((elimStepM segs ent e0 addr nodes).map (mapSnd Prod.fst)) := by
        rw [elimStepM_map]
        exact (nInv_elimStepW ent rd rankOf rr segs e0 addr mE mR entLen _ hN).2
      have hI' := elimInv_elimStepM hmate hseg empty rd rankOf mE mR entLen nodes hN hI
      have hpn' : ((elimStepM segs ent e0 addr nodes).flatMap Prod.fst).Nodup := by
        rw [← flatMap_fst_mapSnd Prod.fst, elimStepM_map]
        exact portsNodup_elimStepW _ (by rw [flatMap_fst_mapSnd]; exact hpn)
      have hsol1 : ∀ q ∈ withLeaf (elimLeaf T X ws segs e0 addr ent k (nodes.map (mapSnd Prod.fst)))
          (stepFrameEqs segs e0 addr ent (nodes.map (mapSnd Prod.fst))), ν q.1 = q.2.1.eval q.2.2 ν :=
        fun q hq => hsol q (List.mem_append_left _ hq)
      have hsol2 : ∀ q ∈ elimFrameEqsV segs e0 addr ent (elimLeaf T X ws segs e0 addr ent) k
          ((elimStepM segs ent e0 addr nodes).map (mapSnd Prod.fst)), ν q.1 = q.2.1.eval q.2.2 ν := by
        rw [elimStepM_map]
        exact fun q hq => hsol q (List.mem_append_right _ hq)
      obtain ⟨i1, i2⟩ := portsTypedL_eliminateM ν k _ hN' hI' hpn' hend hsol2
      rw [elimStepM_map] at i1 i2
      obtain ⟨s1, s2⟩ := portsTypedL_elimStepM hmate hseg empty rd rankOf mE mR entLen nodes hN hI hpn
        (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent (nodes.map (mapSnd Prod.fst)))) hsol1 i1
      exact ⟨s1, s2, i2⟩

include hmate hseg empty mE mR entLen in
/-- **The runs of the elimination typed at the twists of the frames** (Lemmas 13.25, 14.34 and 14.37): every run of
every node and of every cap state of an elimination of ranked marked nodes in order, with distinct ports, that empties
every row is typed at the lifts of its row at the lifts of the elimination, its member read at the leaves of the
occurrences there and the frames at their twists, `N` above the ranks of the entering frames of the nodes, when the
start variables of the closure read the start readers of their labels at the lift one. -/
theorem portsTypedL_frameTwist (K : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)))
    (hN : NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)))
    (hI : ∀ s ∈ nodes, ElimInv T X ws wp st tw P segs addr ent rr s) (hpn : (nodes.flatMap Prod.fst).Nodup)
    (hrows : ∀ s ∈ eliminateM segs ent e0 addr K nodes, s.1 = [])
    (hreads : ReadsAt T X ws st (closeNodesM e0 (eliminateM segs ent e0 addr K nodes)).2
      (closeNodesM e0 (eliminateM segs ent e0 addr K nodes)).1.1 1) (N : ℕ)
    (hNb : ∀ j ∈ allFrames ent (nodes.map (mapSnd Prod.fst)), rankOf j < N) :
    (∀ s ∈ nodes, PortsTypedL T X ws st tw P segs addr
        (frameTwistL (elimFrameEqsV segs e0 addr ent (elimLeaf T X ws segs e0 addr ent) K
          (nodes.map (mapSnd Prod.fst))) N)
        (elimLift T X ws segs e0 addr ent K (nodes.map (mapSnd Prod.fst)) s.1) (mapSnd Prod.fst s)) ∧
      CapPortsAllL T X ws st tw P segs e0 addr ent
        (frameTwistL (elimFrameEqsV segs e0 addr ent (elimLeaf T X ws segs e0 addr ent) K
          (nodes.map (mapSnd Prod.fst))) N) K (nodes.map (mapSnd Prod.fst)) := by
  have hfin := elimInv_eliminateM hmate hseg empty rd rankOf mE mR entLen K nodes hN hI
  have hR := readsAt_close empty _ (fun s hs => (hfin s hs).1) hrows hreads
  obtain ⟨h1, h2⟩ := portsTypedL_eliminateM hmate hseg empty rd rankOf mE mR entLen _ K nodes hN hI hpn
    (fun s hs => ⟨hrows s hs, hR s hs⟩)
    (elimFrameTwistV_solves ent rd rankOf rr segs e0 addr mE mR entLen _ K _ hN N hNb)
  exact ⟨fun s hs => (h1 s hs).1, h2⟩

/-! ## The running lifts of the runs along the elimination -/

end Fits

end SymPlGH.Record.Direct
