module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment

/-!
# The identities of the blocks at the fixed local maps from the steps of the probe evaluator

Lemma 14.36 (at a node with a fixed local map, the support at a column is the union, over the
readings l at its bounded local legs and occurrences and the nonzero directions of its children, scanned
from the right (each local leg and each nonzero child direction giving the next right block), that the
transition table sends to a nonzero row, of {local readings = l} and the direction fibres of the children
at the columns so fixed), Lemma 14.37 (the transition tables; the old output of each child fixes the
middle block).

The entry of the probe evaluator at the lifts at a local coupon followed by a node is the composite step of the
tables on the entry of the local map and the entry of the node (`evalPL_comp_local`); at a tensor product it is the
tensor step on the entries of the two arms, the left arm read at the output left block of the representative of the
right arm (`evalPL_tensor`). The labels of the directions carry the top labels and the labels of the evaluator
(`coreDirCode`): the node after a local map is read at the label `1`, the composite has the top label of the node
followed by that of the local map moved by the twist of the composite; the right arm of a tensor product is read at
its label, the left arm at the top label of the right arm followed by the label moved by the twist of the right arm,
and the tensor product has the top label of the left arm followed by that of the right arm moved by the twist of the
left arm (`topCL`). So the pairs of the tensor table depend on the twist of the left arm (`tensPairsOf`,
`tensDirOf` at the action of that twist).
So the supports and the direction fibres of these nodes are unions over the transition tables:

* `compE_eq_some_some_iff`, `tensE_eq_some_some_iff`: the nonzero entries of the two steps;
* `localPairs`, `localDirPairs`: the pairs of a fibre of the local reading and a direction of the node at which the
  composite table is nonzero, or has the given label;
* `tensPairsOf`, `tensDirOf`: the pairs of directions at which the tensor table is nonzero, or has the given label;
* `localS_of_eval`, `tensS_of_eval`: the identities `localS`, `tensS` of `CoreSegHyps`, at a reading of the local map,
  its top label and the twist through finite tables and at columns of the left arm reached from reached columns;
* `leafS_of_eval`: the identities `leafS` at a leaf read through a finite table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)

/-! ## The nonzero entries of the steps -/

section Steps

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (P : ProbeTables M hsize Λ val)

/-- Whether the composite table sends a local entry and a representative to a nonzero entry with the
representative `r'`. -/
def compTo (x : P.LEntry) (r r' : Fin P.n) : Bool :=
  match x with
  | some (some (_, a)) =>
      match P.comp a r with
      | some (some (_, r'')) => decide (r'' = r')
      | _ => false
  | _ => false

/-- Whether the tensor table sends two representatives to a nonzero entry with the representative `r''`. -/
def tensTo (r r' r'' : Fin P.n) : Bool :=
  match P.tens r r' with
  | some (some (_, s)) => decide (s = r'')
  | _ => false

variable {P}

/-- **The nonzero entries of the composite step**: a nonzero local entry and a nonzero entry whose table is nonzero. -/
theorem compE_eq_some_some_iff (x : P.LEntry) (y : P.Entry) (r' : Fin P.n) :
    (∃ g, P.compE x y = some (some (g, r'))) ↔ ∃ r, (∃ g, y = some (some (g, r))) ∧ compTo P x r r' = true := by
  unfold ProbeTables.compE compTo
  constructor
  · intro ⟨g, h⟩
    split at h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rename_i g₁ a g₂ r
      refine ⟨r, ⟨g₂, rfl⟩, ?_⟩
      split at h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · rename_i g₃ s heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        simp [heq, h.2]
    · exact absurd h (by simp)
  · rintro ⟨r, ⟨g₂, rfl⟩, h⟩
    rcases x with _ | _ | ⟨g₁, a⟩
    · simp at h
    · simp at h
    · simp only at h ⊢
      split at h
      · rename_i g₃ s heq
        simp only [decide_eq_true_eq] at h
        subst h
        rw [heq]
        exact ⟨_, rfl⟩
      · exact absurd h (by simp)

/-- **The nonzero entries of the tensor step**: a nonzero entry of the second arm, a nonzero entry of the first arm at
the output left block of its representative, and a nonzero table. -/
theorem tensE_eq_some_some_iff (x : Fin M.blocks → P.Entry) (y : P.Entry) (r'' : Fin P.n) :
    (∃ g, P.tensE x y = some (some (g, r''))) ↔
      ∃ r' r, (∃ g, y = some (some (g, r'))) ∧ (∃ g, x (P.outLeft r') = some (some (g, r))) ∧
        tensTo P r r' r'' = true := by
  unfold ProbeTables.tensE tensTo
  constructor
  · intro ⟨g, h⟩
    split at h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rename_i g₂ r'
      split at h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · rename_i g₁ r hx
        split at h
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · rename_i g₃ s heq
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨r', r, ⟨g₂, rfl⟩, ⟨g₁, hx⟩, by simp [heq, h.2]⟩
  · rintro ⟨r', r, ⟨g₂, rfl⟩, ⟨g₁, hx⟩, h⟩
    simp only [hx]
    split at h
    · rename_i g₃ s heq
      simp only [decide_eq_true_eq] at h
      subst h
      rw [heq]
      exact ⟨_, rfl⟩
    · exact absurd h (by simp)

end Steps

/-! ## The pairs of the tables -/

section Pairs

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (P : ProbeTables M hsize Λ val) {α : Type}

/-- **The pairs of a fibre of a local reading and a direction of the node with the label `i'`**, at a local map followed
by a node (the top label of the node followed by that of the local map, `topC`): the values of the reading (their
fibres at `idx`) with the twist of `i'` (`locTw`), and the labels of the node whose representative the composite table
of the local entry of the value sends to the representative of `i'`, and whose top label followed by the top label of
the value (`locTop`) is the top label of `i'`. -/
def localDirPairs (vals : List α) (idx : α → ℕ) (locT : α → P.LEntry) (locTop locTw : α → R.Perms)
    (i' : Fin (coreDirN P)) : List (ℕ × Fin (coreDirN P)) :=
  (vals.filter fun a => decide (locTw a = ((coreDirCode P).symm i').2.2)).flatMap fun a =>
    ((List.finRange (coreDirN P)).filter fun j =>
      compTo P (locT a) ((coreDirCode P).symm j).1 ((coreDirCode P).symm i').1 &&
        decide (((coreDirCode P).symm j).2.1 * locTop a = ((coreDirCode P).symm i').2.1)).map fun j => (idx a, j)

/-- The pairs at which the composite table is nonzero. -/
def localPairs (vals : List α) (idx : α → ℕ) (locT : α → P.LEntry) (locTop locTw : α → R.Perms) :
    List (ℕ × Fin (coreDirN P)) :=
  (List.finRange (coreDirN P)).flatMap fun i' => localDirPairs P vals idx locT locTop locTw i'

/-- **The pairs of directions with the label `i''`** of the tensor table, at a tensor product (the top label of the left
arm followed by that of the right arm moved by `mv`, the twist of the left arm acting on the labels; the label of the
right arm): the label of the right arm first. -/
def tensDirOf (mv : R.Perms → R.Perms) (i'' : Fin (coreDirN P)) : List (Fin (coreDirN P) × Fin (coreDirN P)) :=
  (List.finRange (coreDirN P)).flatMap fun j' => ((List.finRange (coreDirN P)).filter fun j =>
    tensTo P ((coreDirCode P).symm j).1 ((coreDirCode P).symm j').1 ((coreDirCode P).symm i'').1 &&
      decide (((coreDirCode P).symm j).2.1 * mv ((coreDirCode P).symm j').2.1 = ((coreDirCode P).symm i'').2.1) &&
      decide (((coreDirCode P).symm j').2.2 = ((coreDirCode P).symm i'').2.2)).map fun j => (j', j)

/-- The pairs of directions at which the tensor table is nonzero. -/
def tensPairsOf (mv : R.Perms → R.Perms) : List (Fin (coreDirN P) × Fin (coreDirN P)) :=
  (List.finRange (coreDirN P)).flatMap fun i'' => tensDirOf P mv i''

variable {P}

/-- Membership in the local direction pairs. -/
theorem mem_localDirPairs {vals : List α} {idx : α → ℕ} {locT : α → P.LEntry} {locTop locTw : α → R.Perms}
    {i' : Fin (coreDirN P)} {x : ℕ × Fin (coreDirN P)} :
    x ∈ localDirPairs P vals idx locT locTop locTw i' ↔ ∃ a ∈ vals, x.1 = idx a ∧
      locTw a = ((coreDirCode P).symm i').2.2 ∧
      compTo P (locT a) ((coreDirCode P).symm x.2).1 ((coreDirCode P).symm i').1 = true ∧
      ((coreDirCode P).symm x.2).2.1 * locTop a = ((coreDirCode P).symm i').2.1 := by
  simp only [localDirPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, htw⟩, j, ⟨hc, ht⟩, rfl⟩
    exact ⟨a, ha, rfl, htw, hc, ht⟩
  · rintro ⟨a, ha, h1, htw, hc, ht⟩
    exact ⟨a, ⟨ha, htw⟩, x.2, ⟨hc, ht⟩, by rw [← h1]⟩

/-- A pair lies in the local pairs exactly when it lies in the local direction pairs of some
    direction. -/
theorem mem_localPairs {vals : List α} {idx : α → ℕ} {locT : α → P.LEntry} {locTop locTw : α → R.Perms}
    {x : ℕ × Fin (coreDirN P)} :
    x ∈ localPairs P vals idx locT locTop locTw ↔ ∃ i', x ∈ localDirPairs P vals idx locT locTop locTw i' := by
  simp [localPairs]

/-- Membership in the tensor directions. -/
theorem mem_tensDirOf {mv : R.Perms → R.Perms} {i'' : Fin (coreDirN P)} {x : Fin (coreDirN P) × Fin (coreDirN P)} :
    x ∈ tensDirOf P mv i'' ↔
      tensTo P ((coreDirCode P).symm x.2).1 ((coreDirCode P).symm x.1).1 ((coreDirCode P).symm i'').1 = true ∧
      ((coreDirCode P).symm x.2).2.1 * mv ((coreDirCode P).symm x.1).2.1 = ((coreDirCode P).symm i'').2.1 ∧
      ((coreDirCode P).symm x.1).2.2 = ((coreDirCode P).symm i'').2.2 := by
  simp only [tensDirOf, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j', j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨x.1, x.2, ⟨⟨h1, h2⟩, h3⟩, rfl⟩

/-- A pair lies in the tensor pairs exactly when it lies in the tensor directions of some
    direction. -/
theorem mem_tensPairsOf {mv : R.Perms → R.Perms} {x : Fin (coreDirN P) × Fin (coreDirN P)} :
    x ∈ tensPairsOf P mv ↔ ∃ i'', x ∈ tensDirOf P mv i'' := by
  simp [tensPairsOf]

end Pairs

/-! ## The identities at the fixed local maps -/

section KindF

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (ok : H → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop)
  (localL stripL leafL : ℕ → Bool)

/-- The entry kinds: the nodes whose supports are those of their entries. -/
def IsEntryKind (k : CoreNodeKind) : Prop := k = .leaf ∨ k = .local ∨ k = .strip ∨ k = .tensor

/-- **The identities of a local coupon followed by a node** (Lemma 14.36): at a composite of a local map and a
node, the local map recognised by the evaluator, and its local entry, its top label moved by the twist of the
composite at its right lift, and the label of the composite read on the domain through finite tables of a reading with
fibres `idx`, the support and the direction fibres are the unions over the pairs of a fibre of the reading and a
direction of the node of `localPairs` and `localDirPairs`. The node is read at the label and the twist `1`
(`evalPL`), and the top label of the composite is that of the node followed by that of the local map moved by the
twist of the composite (`topCL`). -/
theorem localS_of_eval (v : CoreVisit.Of Wk) (f g : CExpr S) (hc : v.row.node = .comp f g)
    (hk : coreKind localL stripL leafL (.comp f g) = .local) (hloc : Ev.isLocal f = true)
    (hkg : IsEntryKind (coreKind localL stripL leafL g))
    {α : Type} (vals : List α) (rdg : (Fin N → Fin q) → α) (idx : α → ℕ) (locT : α → Ev.P.LEntry)
    (locTop locTw : α → R.Perms)
    (hLH : ∀ z, D z → Ev.LH z f ((v.row.y z).take (nVars f)) v.row.off v.row.ρ (v.tw z) v.s = locT (rdg z))
    (hTop : ∀ z, D z → Wk.act (permTwist (Wk.outP f) (Wk.outP g) v.row.ρ)
      (topCL Wk.code Wk.act Wk.inProgram Wk.outP f ((v.row.y z).take (nVars f)) v.row.ρ) = locTop (rdg z))
    (hTw : ∀ z, D z → v.tw z = locTw (rdg z))
    (hmem : ∀ z, D z → rdg z ∈ vals) (rel : ℕ → (Fin N → Fin q) → Prop)
    (hfib : ∀ a ∈ vals, ∀ z, rel (idx a) z ↔ D z ∧ rdg z = a) :
    (∀ col z, CoreVisit.NzF Wk Ev ok D localL stripL leafL v col z ↔
      D z ∧ ∃ x ∈ localPairs Ev.P vals idx locT locTop locTw, rel x.1 z ∧
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v f g) col x.2 z) ∧
    ∀ col i' z, CoreVisit.DrF Wk Ev ok D localL stripL leafL v col i' z ↔
      D z ∧ ∃ x ∈ localDirPairs Ev.P vals idx locT locTop locTw i', rel x.1 z ∧
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v f g) col x.2 z := by
  have hkv : coreKind localL stripL leafL v.row.node = .local := by rw [hc]; exact hk
  have e1 := nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inr (Or.inl hkv))
  have e2 := nzF_of_kind_entry Wk Ev ok D localL stripL leafL (CoreVisit.armCR Wk v f g) hkg
  -- the entry of the composite is the composite step on the local entry and the entry of the node
  have hent : ∀ z col, CoreVisit.entryOf Wk Ev v z col =
      Ev.P.compE (Ev.LH z f ((v.row.y z).take (nVars f)) v.row.off v.row.ρ (v.tw z) v.s)
        (CoreVisit.entryOf Wk Ev (CoreVisit.armCR Wk v f g) z col) := by
    intro z col
    unfold CoreVisit.entryOf CoreEval.eval
    rw [hc, evalPL_comp_local _ _ hloc]
    rfl
  -- the top label of the composite is that of the node followed by the moved top label of the local map
  have htop : ∀ z, CoreVisit.topOf Wk v z = CoreVisit.topOf Wk (CoreVisit.armCR Wk v f g) z *
      Wk.act (permTwist (Wk.outP f) (Wk.outP g) v.row.ρ)
        (topCL Wk.code Wk.act Wk.inProgram Wk.outP f ((v.row.y z).take (nVars f)) v.row.ρ) := by
    intro z
    unfold CoreVisit.topOf
    rw [hc]
    rfl
  -- the directions of the composite
  have hdir : ∀ col i' z, CoreVisit.entryDir Wk Ev ok D v col i' z ↔
      D z ∧ ∃ x ∈ localDirPairs Ev.P vals idx locT locTop locTw i', rel x.1 z ∧
        CoreVisit.entryDir Wk Ev ok D (CoreVisit.armCR Wk v f g) col x.2 z := by
    intro col i' z
    constructor
    · rintro ⟨hok, hz, hex, htp, htw⟩
      rw [hent z col] at hex
      rw [htop z] at htp
      obtain ⟨r, ⟨g₂, hy⟩, hto⟩ := (compE_eq_some_some_iff _ _ _).mp hex
      rw [hLH z hz] at hto
      rw [hTop z hz] at htp
      rw [hTw z hz] at htw
      refine ⟨hz, (idx (rdg z), coreDirCode Ev.P (r, CoreVisit.topOf Wk (CoreVisit.armCR Wk v f g) z, 1)),
        mem_localDirPairs.mpr ⟨rdg z, hmem z hz, rfl, htw, ?_, ?_⟩, (hfib _ (hmem z hz) z).mpr ⟨hz, rfl⟩,
        (CoreVisit.entryDir_code_iff Wk Ev ok D _ col r _ _ z).mpr ⟨hok, hz, ⟨g₂, hy⟩, rfl, rfl⟩⟩
      · rw [Equiv.symm_apply_apply]
        exact hto
      · rw [Equiv.symm_apply_apply]
        exact htp
    · rintro ⟨hz, x, hx, hrel, hok, -, ⟨g₂, hy⟩, htp, -⟩
      obtain ⟨a, ha, h1, htw, hto, htp'⟩ := mem_localDirPairs.mp hx
      rw [h1] at hrel
      obtain ⟨-, hra⟩ := (hfib a ha z).mp hrel
      refine ⟨hok, hz, ?_, ?_, ?_⟩
      · rw [hent z col]
        refine (compE_eq_some_some_iff _ _ _).mpr ⟨_, ⟨g₂, hy⟩, ?_⟩
        rw [hLH z hz, hra]
        exact hto
      · rw [htop z, htp, hTop z hz, hra]
        exact htp'
      · rw [hTw z hz, hra]
        exact htw
  refine ⟨fun col z => ?_, fun col i' z => ?_⟩
  · rw [e1.1, e2.2, CoreVisit.entryNZ_iff_exists_entryDir]
    constructor
    · rintro ⟨i', hd⟩
      obtain ⟨hz, x, hx, hrel, hd'⟩ := (hdir col i' z).mp hd
      exact ⟨hz, x, mem_localPairs.mpr ⟨i', hx⟩, hrel, hd'⟩
    · rintro ⟨hz, x, hx, hrel, hd⟩
      obtain ⟨i', hx'⟩ := mem_localPairs.mp hx
      exact ⟨i', (hdir col i' z).mpr ⟨hz, x, hx', hrel, hd⟩⟩
  · rw [e1.2, e2.2]
    exact hdir col i' z

/-- **The identities of a tensor product of nodes** (Lemma 14.36; Lemma 14.37: the old output of the right arm fixes
the middle block): at a tensor product, the left arm read at the left lift of the output of the right arm, the support
and the direction fibres are the unions over the pairs of directions of `tensPairsOf` and `tensDirOf` at the twist of
the left arm, when the output left block of a direction of the right arm at a reached column is reached at the lift of
the left arm. The right arm is read at the label and the twist of the tensor product, the left arm at the label
`top g · act t h` and the twist `t s` (`evalPL`), and the top label of the tensor product is that of the left arm
followed by that of the right arm moved by the twist of the left arm (`topCL`). -/
theorem tensS_of_eval (v : CoreVisit.Of Wk) (f g : CExpr S) (hc : v.row.node = .tensor f g)
    (hk : coreKind localL stripL leafL (.tensor f g) = .tensor)
    (hkf : IsEntryKind (coreKind localL stripL leafL f)) (hkg : IsEntryKind (coreKind localL stripL leafL g))
    (hreach : ∀ col z g₂ r', ok v.row.ρ col → D z →
      CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk v f g) z col = some (some (g₂, r')) →
        ok (permLift (Wk.outP g) v.row.ρ) (Ev.P.outLeft r')) :
    (∀ col z, CoreVisit.NzF Wk Ev ok D localL stripL leafL v col z ↔
      D z ∧ ∃ x ∈ tensPairsOf Ev.P (Wk.act (permTwist (Wk.inProgram f) (Wk.outP f) (permLift (Wk.outP g) v.row.ρ))),
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armTR Wk v f g) col x.1 z ∧
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armTL Wk v f g)
          (coreDirOutLeft Ev.P x.1) x.2 z) ∧
    ∀ col i'' z, CoreVisit.DrF Wk Ev ok D localL stripL leafL v col i'' z ↔
      D z ∧ ∃ x ∈ tensDirOf Ev.P (Wk.act (permTwist (Wk.inProgram f) (Wk.outP f) (permLift (Wk.outP g) v.row.ρ))) i'',
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armTR Wk v f g) col x.1 z ∧
        CoreVisit.DrF Wk Ev ok D localL stripL leafL (CoreVisit.armTL Wk v f g)
          (coreDirOutLeft Ev.P x.1) x.2 z := by
  have hkv : coreKind localL stripL leafL v.row.node = .tensor := by rw [hc]; exact hk
  have e1 := nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inr (Or.inr (Or.inr hkv)))
  have eF := nzF_of_kind_entry Wk Ev ok D localL stripL leafL (CoreVisit.armTL Wk v f g) hkf
  have eG := nzF_of_kind_entry Wk Ev ok D localL stripL leafL (CoreVisit.armTR Wk v f g) hkg
  -- the entry of the tensor product is the tensor step on the entries of the arms
  have hent : ∀ z col, CoreVisit.entryOf Wk Ev v z col =
      Ev.P.tensE (fun c₁ => CoreVisit.entryOf Wk Ev (CoreVisit.armTL Wk v f g) z c₁)
        (CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk v f g) z col) := by
    intro z col
    unfold CoreVisit.entryOf CoreEval.eval
    rw [hc, evalPL_tensor]
    rfl
  -- the top label of the tensor product is that of the left arm followed by the moved top label of the right arm
  have htop : ∀ z, CoreVisit.topOf Wk v z =
      CoreVisit.topOf Wk (CoreVisit.armTL Wk v f g) z *
        Wk.act (permTwist (Wk.inProgram f) (Wk.outP f) (permLift (Wk.outP g) v.row.ρ))
          (CoreVisit.topOf Wk (CoreVisit.armTR Wk v f g) z) := by
    intro z
    unfold CoreVisit.topOf
    rw [hc]
    rfl
  have hdir : ∀ col i'' z, CoreVisit.entryDir Wk Ev ok D v col i'' z ↔
      D z ∧ ∃ x ∈ tensDirOf Ev.P (Wk.act (permTwist (Wk.inProgram f) (Wk.outP f) (permLift (Wk.outP g) v.row.ρ))) i'',
        CoreVisit.entryDir Wk Ev ok D (CoreVisit.armTR Wk v f g) col x.1 z ∧
        CoreVisit.entryDir Wk Ev ok D (CoreVisit.armTL Wk v f g) (coreDirOutLeft Ev.P x.1)
          x.2 z := by
    intro col i'' z
    constructor
    · rintro ⟨hok, hz, hex, htp, htw⟩
      rw [hent z col] at hex
      rw [htop z] at htp
      obtain ⟨r', r, ⟨g₂, hy⟩, ⟨g₁, hx⟩, hto⟩ := (tensE_eq_some_some_iff _ _ _).mp hex
      refine ⟨hz, (coreDirCode Ev.P (r', CoreVisit.topOf Wk (CoreVisit.armTR Wk v f g) z, v.tw z),
        coreDirCode Ev.P (r, CoreVisit.topOf Wk (CoreVisit.armTL Wk v f g) z,
          (CoreVisit.armTL Wk v f g).tw z)), mem_tensDirOf.mpr ⟨?_, ?_, ?_⟩,
        (CoreVisit.entryDir_code_iff Wk Ev ok D _ col r' _ _ z).mpr ⟨hok, hz, ⟨g₂, hy⟩, rfl, rfl⟩, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        exact hto
      · simp only [Equiv.symm_apply_apply]
        exact htp
      · simp only [Equiv.symm_apply_apply]
        exact htw
      · simp only
        rw [coreDirOutLeft_code]
        exact (CoreVisit.entryDir_code_iff Wk Ev ok D _ _ r _ _ z).mpr
          ⟨hreach col z g₂ r' hok hz hy, hz, ⟨g₁, hx⟩, rfl, rfl⟩
    · rintro ⟨hz, x, hx, ⟨hok, -, ⟨g₂, hy⟩, htp₂, htw₂⟩, ⟨-, -, ⟨g₁, hxf⟩, htp₁, -⟩⟩
      obtain ⟨h1, h2, h3⟩ := mem_tensDirOf.mp hx
      refine ⟨hok, hz, ?_, ?_, ?_⟩
      · rw [hent z col]
        exact (tensE_eq_some_some_iff _ _ _).mpr ⟨_, _, ⟨g₂, hy⟩, ⟨g₁, hxf⟩, h1⟩
      · rw [htop z, htp₁, htp₂]
        exact h2
      · rw [← h3]
        exact htw₂
  refine ⟨fun col z => ?_, fun col i'' z => ?_⟩
  · rw [e1.1, eF.2, eG.2, CoreVisit.entryNZ_iff_exists_entryDir]
    constructor
    · rintro ⟨i'', hd⟩
      obtain ⟨hz, x, hx, h1, h2⟩ := (hdir col i'' z).mp hd
      exact ⟨hz, x, mem_tensPairsOf.mpr ⟨i'', hx⟩, h1, h2⟩
    · rintro ⟨hz, x, hx, h1, h2⟩
      obtain ⟨i'', hx'⟩ := mem_tensPairsOf.mp hx
      exact ⟨i'', (hdir col i'' z).mpr ⟨hz, x, hx', h1, h2⟩⟩
  · rw [e1.2, eF.2, eG.2]
    exact hdir col i'' z

/-- Whether an entry is a ledger times a representative. -/
def entryIsNZ {P : ProbeTables M hsize Λ val} (x : P.Entry) : Bool :=
  match x with
  | some (some _) => true
  | _ => false

/-- Whether an entry is a ledger times the representative `r`. -/
def entryRepIs {P : ProbeTables M hsize Λ val} (x : P.Entry) (r : Fin P.n) : Bool :=
  match x with
  | some (some (_, r')) => decide (r' = r)
  | _ => false

/-- An entry is nonzero iff it is a nonzero support entry. -/
theorem entryIsNZ_iff {P : ProbeTables M hsize Λ val} (x : P.Entry) :
    entryIsNZ x = true ↔ ∃ g r, x = some (some (g, r)) := by
  rcases x with _ | _ | ⟨g, r⟩ <;> simp [entryIsNZ]

/-- An entry has representative `r` iff it is a support entry at `r`. -/
theorem entryRepIs_iff {P : ProbeTables M hsize Λ val} (x : P.Entry) (r : Fin P.n) :
    entryRepIs x r = true ↔ ∃ g, x = some (some (g, r)) := by
  rcases x with _ | _ | ⟨g, r'⟩ <;> simp [entryRepIs]

open Classical in
/-- **The pieces of the support of a leaf at a column**: at a column reached at its lift, the fibres of the values of
its reading at which its table is nonzero. -/
def leafSupOf {α : Type} (okc : Prop) (vals : List α) (idx : α → ℕ) (leafT : α → Ev.P.Entry) : List (List ℕ) :=
  if okc then (vals.filter fun a => entryIsNZ (leafT a)).map fun a => [idx a] else []

open Classical in
/-- **The pieces of a direction of a leaf at a column**: the fibres of the values at which its table has the
representative, and its top label and twist (`leafTop`, `leafTw`) are those, of the label `i`. -/
def leafDirOf {α : Type} (okc : Prop) (vals : List α) (idx : α → ℕ) (leafT : α → Ev.P.Entry)
    (leafTop leafTw : α → R.Perms) (i : Fin (coreDirN Ev.P)) : List (List ℕ) :=
  if okc then (vals.filter fun a => entryRepIs (leafT a) ((coreDirCode Ev.P).symm i).1 &&
      decide (leafTop a = ((coreDirCode Ev.P).symm i).2.1) && decide (leafTw a = ((coreDirCode Ev.P).symm i).2.2)).map
    fun a => [idx a] else []

/-- **The identities of a leaf read through a finite table** (Lemma 14.36): at a
node read by the leaf handle, whose handle, top label and twist are on the domain tables of a reading with finitely
many
values (their fibres at `idx`), the support and the direction fibres are the unions of the fibres of the values at
which the table is nonzero, or has the representative, the top label and the twist. -/
theorem leafS_of_eval (v : CoreVisit.Of Wk) (hk : coreKind localL stripL leafL v.row.node = .leaf)
    (hleaf : ProbeLeaf Ev.isLocal Ev.isStripP v.row.node) {α : Type} (vals : List α)
    (rdg : (Fin N → Fin q) → α) (idx : α → ℕ) (leafT : α → Fin M.blocks → Ev.P.Entry)
    (leafTop leafTw : α → R.Perms)
    (hPH : ∀ z, D z → ∀ col, Ev.PH z v.row.node (v.row.y z) v.row.off v.row.ρ (v.tw z) v.s (v.sv z) col =
      leafT (rdg z) col)
    (hTop : ∀ z, D z → CoreVisit.topOf Wk v z = leafTop (rdg z))
    (hTw : ∀ z, D z → v.tw z = leafTw (rdg z))
    (hmem : ∀ z, D z → rdg z ∈ vals) (rel : ℕ → (Fin N → Fin q) → Prop)
    (hfib : ∀ a ∈ vals, ∀ z, rel (idx a) z ↔ D z ∧ rdg z = a) :
    (∀ col z, CoreVisit.NzF Wk Ev ok D localL stripL leafL v col z ↔
      D z ∧ ∃ js ∈ leafSupOf Wk Ev (ok v.row.ρ col) vals idx (fun a => leafT a col), ∀ j ∈ js, rel j z) ∧
    ∀ col i z, CoreVisit.DrF Wk Ev ok D localL stripL leafL v col i z ↔
      D z ∧ ∃ js ∈ leafDirOf Wk Ev (ok v.row.ρ col) vals idx (fun a => leafT a col) leafTop leafTw i,
        ∀ j ∈ js, rel j z := by
  have e := nzF_of_kind_entry Wk Ev ok D localL stripL leafL v (Or.inl hk)
  have hent : ∀ z, D z → ∀ col, CoreVisit.entryOf Wk Ev v z col = leafT (rdg z) col := by
    intro z hz col
    unfold CoreVisit.entryOf CoreEval.eval
    rw [evalPL_leaf _ hleaf, hPH z hz col]
  have hpieces : ∀ (p : α → Bool) z, D z →
      ((∃ js ∈ (vals.filter p).map fun a => [idx a], ∀ j ∈ js, rel j z) ↔ p (rdg z) = true) := by
    intro p z hz
    rw [coreExists_mem_map_iff]
    simp only [List.mem_singleton, forall_eq, List.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, hp⟩, hrel⟩
      obtain ⟨-, rfl⟩ := (hfib a ha z).mp hrel
      exact hp
    · intro hp
      exact ⟨rdg z, ⟨hmem z hz, hp⟩, (hfib _ (hmem z hz) z).mpr ⟨hz, rfl⟩⟩
  refine ⟨fun col z => ?_, fun col i z => ?_⟩
  · rw [e.1]
    unfold CoreVisit.entryNZ leafSupOf
    by_cases hok : ok v.row.ρ col
    · rw [ite_eq_left hok]
      constructor
      · rintro ⟨-, hz, g, r, hg⟩
        refine ⟨hz, (hpieces _ z hz).mpr ?_⟩
        show entryIsNZ (leafT (rdg z) col) = true
        rw [← hent z hz col, hg]
        rfl
      · rintro ⟨hz, h⟩
        have h' : entryIsNZ (leafT (rdg z) col) = true := (hpieces _ z hz).mp h
        rw [← hent z hz col] at h'
        exact ⟨hok, hz, (entryIsNZ_iff _).mp h'⟩
    · rw [ite_eq_right hok]
      exact ⟨fun h => absurd h.1 hok, fun ⟨_, js, hjs, _⟩ => absurd hjs List.not_mem_nil⟩
  · rw [e.2]
    unfold leafDirOf
    by_cases hok : ok v.row.ρ col
    · rw [ite_eq_left hok]
      constructor
      · rintro ⟨-, hz, ⟨g, hg⟩, htp, htw⟩
        refine ⟨hz, (hpieces _ z hz).mpr ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨(entryRepIs_iff _ _).mpr ⟨g, ?_⟩, ?_⟩, ?_⟩
        · rw [← hent z hz col]
          exact hg
        · rw [← hTop z hz]
          exact htp
        · rw [← hTw z hz]
          exact htw
      · rintro ⟨hz, h⟩
        have h' := (hpieces _ z hz).mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        obtain ⟨⟨h1, h2⟩, h3⟩ := h'
        obtain ⟨g, hg⟩ := (entryRepIs_iff _ _).mp h1
        refine ⟨hok, hz, ⟨g, ?_⟩, ?_, ?_⟩
        · rw [hent z hz col]
          exact hg
        · rw [hTop z hz]
          exact h2
        · rw [hTw z hz]
          exact h3
    · rw [ite_eq_right hok]
      exact ⟨fun h => absurd h.1 hok, fun ⟨_, js, hjs, _⟩ => absurd hjs List.not_mem_nil⟩

end KindF

end SymPlGH.Evaluation.Odd.Record
