module

public import SymPlGH.Paper.Section14RecordRunFold

/-!
# A move exists, read on the dart code (Lemma 14.5 on records)

A record of the run describes an unmarked open state whose darts are enumerated by the dart code of the record, with
its rotation, pairing and face colours (`Denotes`); the open state carries the data of the open selector with no
protected vertex (`UInv.sel`). Lemma 14.5 (`openSelector`) gives a move of the open state at some dart, and the move is
read on the dart code at the number of that dart (`selection`): a vertex of degree two with distinct neighbours, a
bigon other than the outer face whose two edges have different faces on their other sides, or a doubled leaf whose
bigon is not the outer face, the hub of an unshaded one having degree at least four (it has a third dart, and the
faces round it alternate in colour). The separating bigon needs a protected vertex, and does not occur.

`selectMove` returns the first move and dart in order at which the configuration applies; it returns nothing exactly
when no move applies, and so, on a record of the run, exactly when the remaining graph is empty.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Reading a permutation on the dart code -/

section Read

variable {Dt : Type} {c : DartCode} (e : Dt ≃ Fin c.count)

/-- The iterates of a map of the dart code that reads a permutation of the darts are the powers. -/
theorem iterate_read {f : ℕ → ℕ} {p : Equiv.Perm Dt} (hf : ∀ z, f (e z).val = (e (p z)).val) :
    ∀ (k : ℕ) (z : Dt), f^[k] (e z).val = (e ((p ^ k) z)).val
  | 0, z => rfl
  | k + 1, z => by
      rw [Function.iterate_succ_apply, hf, iterate_read hf k (p z), pow_succ, Equiv.Perm.mul_apply]

/-- Two darts on one cycle of a map of the dart code that reads a permutation lie on one cycle of it. -/
theorem sameCycle_of_read {f : ℕ → ℕ} {p : Equiv.Perm Dt} (hf : ∀ z, f (e z).val = (e (p z)).val) {a b : Dt}
    (h : c.SameCycle f (e a).val (e b).val) : p.SameCycle a b := by
  obtain ⟨k, -, hk⟩ := List.any_eq_true.1 h
  rw [beq_iff_eq, iterate_read e hf] at hk
  exact ⟨k, by rw [zpow_natCast]; exact e.injective (Fin.ext hk)⟩

/-- A dart of a map of the dart code that reads a permutation, `k ≤ count` steps on, lies on its cycle. -/
theorem sameCycle_iterate {f : ℕ → ℕ} {p : Equiv.Perm Dt} (hf : ∀ z, f (e z).val = (e (p z)).val) (z : Dt)
    {k : ℕ} (hk : k ≤ c.count) : c.SameCycle f (e z).val (e ((p ^ k) z)).val := by
  refine List.any_eq_true.2 ⟨k, List.mem_range.2 (by omega), ?_⟩
  rw [beq_iff_eq, iterate_read e hf]

end Read

/-! ## Lemma 14.5 on records -/

/-- Every configuration of a move lies at a dart of the remaining graph. -/
theorem Applies.lt {r : Record} : ∀ {kind : MoveKind} {d : ℕ}, Applies r kind d → d < r.graph.count
  | .contraction, _, h => h.1
  | .shadedBigon, _, h => h.1
  | .unshadedBigon, _, h => h.1
  | .shadedLeaf, _, h => h.1
  | .unshadedLeaf, _, h => h.1

section Selection

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **A move of the unmarked open state is a move of the record** at the number of its dart. -/
theorem applies_of_openMove {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {st : OState Dt}
    (dn : Denotes Kt K r nm st) (sel : OpenSelectorData st.S st.C st.OuterP (fun _ => False)) {d : Dt}
    (move : OpenMoveAt st.S st.C st.OuterP (fun _ => False) d) : ∃ kind i, Applies r kind i := by
  obtain ⟨e, hL, hR, -, hC, -, -, -, outer, inner, hfaces, hO, -⟩ := dn.darts
  obtain ⟨ds₀, hpieces, -, j, -, hds, -⟩ := hO.resolve_right fun hc => (hc.2.1 ▸ e d).elim0
  have hL' : ∀ z, r.graph.L (e z).val = (e (st.S.left z)).val := fun z => (hL z).symm
  have hR' : ∀ z, r.graph.R (e z).val = (e (st.S.right z)).val := fun z => (hR z).symm
  have hF' : ∀ z, r.graph.F (e z).val = (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val := by
    intro z
    show r.graph.L (r.graph.R (e z).val) = _
    rw [hR', hL']
    rfl
  have hS : ∀ z, r.graph.shadedAt (e z).val = st.C.faceColour z := fun z => (hC z).symm
  have hinj : ∀ {a b : Dt}, (e a).val = (e b).val → a = b := fun h => e.injective (Fin.ext h)
  -- the outer face of the record
  have hout : ∀ z, (e z).val ∈ r.outerDarts → st.OuterP z := by
    intro z hz
    rw [Record.outerDarts, hfaces] at hz
    refine ⟨ds₀, by simp [hpieces, facePieces], ?_⟩
    rw [hds, List.mem_rotate]
    simp only [dartsOf, List.mem_filterMap]
    exact ⟨(e z).val, hz, by simp⟩
  rcases move with ⟨two, -, apart⟩ | ⟨two, notOuter, apart⟩ | ⟨two, -, petal, notOuter⟩ |
      ⟨-, -, -, -, ⟨m, hm, -⟩, -⟩
  · -- a vertex of degree two with distinct neighbours
    refine ⟨.contraction, (e d).val, (e d).isLt, ?_, ?_, ?_⟩
    · rw [hL', hL', two.second_to_first]
    · rw [hL']; exact fun h => two.first_moved (hinj h)
    · rw [hL', hR', hR']
      exact fun h => apart (sameCycle_of_read e hL' h)
  · -- a bigon other than the outer face
    have hb : r.graph.F (r.graph.F (e d).val) = (e d).val := by rw [hF', hF', two.second_to_first]
    have hne : r.graph.F (e d).val ≠ (e d).val := by rw [hF']; exact fun h => two.first_moved (hinj h)
    have hno : (e d).val ∉ r.outerDarts := fun h => notOuter (hout d h)
    have hap : ¬ r.graph.SameCycle r.graph.F (r.graph.R (e d).val) (r.graph.R (r.graph.F (e d).val)) := by
      rw [hF', hR', hR']
      exact fun h => apart (sameCycle_of_read e hF' h)
    cases hcol : st.C.faceColour d
    · exact ⟨.unshadedBigon, (e d).val, (e d).isLt, hb, hne, hno, by rw [hS, hcol], hap⟩
    · exact ⟨.shadedBigon, (e d).val, (e d).isLt, hb, hne, hno, by rw [hS, hcol], hap⟩
  · -- a doubled leaf whose bigon is not the outer face
    have hb : r.graph.L (r.graph.L (e d).val) = (e d).val := by rw [hL', hL', two.second_to_first]
    have hne : r.graph.L (e d).val ≠ (e d).val := by rw [hL']; exact fun h => two.first_moved (hinj h)
    have hpet : r.graph.L (r.graph.R (e d).val) = r.graph.R (r.graph.L (e d).val) := by
      rw [hR', hL', hL', hR', petal]
    have hno : (e d).val ∉ r.outerDarts := fun h => notOuter (hout d h)
    cases hcol : st.C.faceColour d
    · -- unshaded: the hub has four distinct darts
      refine ⟨.unshadedLeaf, (e d).val, (e d).isLt, hb, hne, hpet, hno, by rw [hS, hcol], ?_⟩
      have leaf : LeafAt st.S st.OuterP (fun _ => False) d := ⟨two, id, petal, notOuter⟩
      have hub := LeafAt.hub_moved_of_white sel leaf hcol
      set L := st.S.left
      set z := st.S.right d
      have h1 : L z = st.S.right (L d) := petal
      have z01 : L z ≠ z := by
        rw [h1]; intro h; exact two.first_moved (st.S.right.injective h)
      have z02 : L (L z) ≠ z := by rw [h1]; exact hub
      have z12 : L (L z) ≠ L z := fun h => z01 (L.injective h)
      have col : ∀ y, st.C.faceColour (L y) = !st.C.faceColour y := fun y => st.C.colour_at_next_vertex y
      have z03 : L (L (L z)) ≠ z := by
        intro h
        have := congrArg st.C.faceColour h
        rw [col, col, col] at this
        cases hz : st.C.faceColour z <;> simp [hz] at this
      have z13 : L (L (L z)) ≠ L z := fun h => z02 (L.injective h)
      have z23 : L (L (L z)) ≠ L (L z) := fun h => z12 (L.injective h)
      let l4 : List ℕ := [(e z).val, (e (L z)).val, (e (L (L z))).val, (e (L (L (L z)))).val]
      have hne' : ∀ {a b : Dt}, a ≠ b → (e a).val ≠ (e b).val := fun h h' => h (hinj h')
      have nd : l4.Nodup := by
        simp [l4, hne' z01.symm, hne' z02.symm, hne' z03.symm, hne' z12.symm, hne' z13.symm, hne' z23.symm]
      have sub4 : l4 ⊆ List.range r.graph.count := by
        intro a ha
        simp only [l4, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> exact List.mem_range.2 (Fin.isLt _)
      have hcount : 4 ≤ r.graph.count := by
        have := (nd.subperm sub4).length_le
        simpa [l4] using this
      have hpow : ∀ k : ℕ, (L ^ k) z = L^[k] z := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
      have sub : l4 ⊆ (List.range r.graph.count).filter fun i =>
          decide (r.graph.SameCycle r.graph.L (r.graph.R (e d).val) i) := by
        intro a ha
        rw [List.mem_filter]
        refine ⟨sub4 ha, ?_⟩
        rw [hR', decide_eq_true_iff]
        simp only [l4, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · simpa [hpow] using sameCycle_iterate e hL' z (k := 0) (by omega)
        · simpa [hpow] using sameCycle_iterate e hL' z (k := 1) (by omega)
        · simpa [hpow] using sameCycle_iterate e hL' z (k := 2) (by omega)
        · simpa [hpow] using sameCycle_iterate e hL' z (k := 3) (by omega)
      simpa [l4] using (nd.subperm sub).length_le
    · exact ⟨.shadedLeaf, (e d).val, (e d).isLt, hb, hne, hpet, hno, by rw [hS, hcol]⟩
  · exact hm.elim

end Selection

section Spec

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **Lemma 14.5 on records** (`openSelector`, read on the dart code): a record of the run whose remaining graph has
an edge has a dart at which one of the five moves applies. -/
theorem selection : SelectionSpec D K Kt letters decs PM := by
  intro x r h hpos
  obtain ⟨nm, Dt, _, _, st, dn, u, -⟩ := h.2.2.2.2.2.2.2.2.2
  obtain ⟨e, -⟩ := dn.darts
  obtain ⟨d, -, move⟩ := openSelector Dt st.S st.C st.OuterP (fun _ => False) u.sel (e.symm ⟨0, hpos⟩)
  exact applies_of_openMove dn u.sel move

end Spec

/-! ## The selection -/

/-- The five moves, in order. -/
def MoveKind.all : List MoveKind := [.contraction, .shadedBigon, .unshadedBigon, .shadedLeaf, .unshadedLeaf]

theorem MoveKind.mem_all (k : MoveKind) : k ∈ MoveKind.all := by cases k <;> simp [MoveKind.all]

/-- The moves and darts of a record, in order. -/
def moveCandidates (r : Record) : List (MoveKind × ℕ) :=
  (List.range r.graph.count).flatMap fun d => MoveKind.all.map fun k => (k, d)

open Classical in
/-- **The selection of a move**: the code of the first move and the dart at which it applies, in order. -/
def selectMove (r : Record) : Option (ℕ × ℕ) :=
  ((moveCandidates r).find? fun kd => decide (Applies r kd.1 kd.2)).map fun kd => (kd.1.code, kd.2)

/-- A selected move applies. -/
theorem selectMove_some {r : Record} {c d : ℕ} (h : selectMove r = some (c, d)) :
    ∃ kind, kind.code = c ∧ Applies r kind d := by
  classical
  unfold selectMove at h
  obtain ⟨⟨k, d'⟩, hf, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have := List.find?_some hf
  exact ⟨k, rfl, by simpa using this⟩

/-- **No move is selected exactly when no move applies.** -/
theorem selectMove_eq_none_iff (r : Record) : selectMove r = none ↔ ¬ ∃ kind d, Applies r kind d := by
  classical
  unfold selectMove
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · rintro h ⟨kind, d, ha⟩
    have hm : (kind, d) ∈ moveCandidates r := by
      simp only [moveCandidates, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨d, ha.lt, kind, MoveKind.mem_all kind, rfl⟩
    exact h _ hm (by simpa using ha)
  · intro h kd _ hkd
    exact h ⟨kd.1, kd.2, by simpa using hkd⟩

/-- **On a record of the run, no move is selected exactly when the remaining graph is empty.** -/
theorem selectMove_eq_none_iff_count {n : ℕ} {P : Presentation n n} {R : ResiduePalette P}
    {D : FramedProductData P R} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {x : Input D} {r : Record}
    (h : Holds D K Kt letters decs PM x r) : selectMove r = none ↔ r.graph.count = 0 := by
  rw [selectMove_eq_none_iff]
  constructor
  · intro hn
    by_contra hc
    exact hn (selection D K Kt letters decs PM x r h (Nat.pos_of_ne_zero hc))
  · rintro hc ⟨kind, d, ha⟩
    have := ha.lt
    omega

/-- **The selection of Lemma 14.5** meets the specification of the run. -/
theorem selectMove_spec {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
    (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) : SelectSpec D K Kt letters decs PM selectMove :=
  ⟨fun _ _ _ h => selectMove_some h, fun x r h hpos hn =>
    (selectMove_eq_none_iff r).1 hn (selection D K Kt letters decs PM x r h hpos)⟩

end SymPlGH.Paper.Section14Record
