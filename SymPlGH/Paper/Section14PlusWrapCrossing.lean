module

public import SymPlGH.Paper.Section14PlusWrapCut

/-!
# The block of a crossing wrap at a given position

Each outer wrap contributes four steps to the path. Dividing the length
of that path by four selects the block in the order used by `refsCut`,
even for repeated references. Inside all the wraps only the path in the
earlier disc remains.
-/

@[expose] public section

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The wrap of the reference at index `j` in the stack. -/
theorem p36_crossWraps_at (leaf : Disc Letter (Piece P) → Bool) (s : Bool)
    (Δ : Disc Letter (Piece P)) {rs : List (ℕ × Bool)} {j : ℕ} {q : ℕ × Bool} (hq : rs[j]? = some q) :
    (crossWrap Cat ws s [(Cat.flatAddr ws q.1, q.2)] (crossWraps Cat ws s (rs.drop (j + 1)) Δ),
      p36WrapSteps j) ∈ discPrunedFamily leaf (crossWraps Cat ws s rs Δ) := by
  induction rs generalizing j with
  | nil => simp at hq
  | cons z rs ih =>
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
          subst z
          simp [crossWraps, crossWrap, discPrunedFamily, p36WrapSteps]
      | succ j =>
          simp only [List.getElem?_cons_succ] at hq
          simp only [crossWraps, crossWrap, List.foldr_cons, List.drop_succ_cons, discPrunedFamily,
            List.mem_cons, List.mem_map, p36WrapSteps]
          exact Or.inr ⟨_, ih hq, rfl⟩

/-- A member either belongs to the inner disc or is one of the wrapping blocks. -/
theorem p36_crossWraps_source (leaf : Disc Letter (Piece P) → Bool) (s : Bool)
    (Δ : Disc Letter (Piece P)) (rs : List (ℕ × Bool)) {δ : Disc Letter (Piece P)} {t : List Step}
    (h : (δ, t) ∈ discPrunedFamily leaf (crossWraps Cat ws s rs Δ)) :
    (∃ u, (δ, u) ∈ discPrunedFamily leaf Δ ∧ t = p36WrapSteps rs.length ++ u) ∨
    ∃ j q, rs[j]? = some q ∧ t = p36WrapSteps j ∧
      δ = crossWrap Cat ws s [(Cat.flatAddr ws q.1, q.2)] (crossWraps Cat ws s (rs.drop (j + 1)) Δ) := by
  induction rs generalizing t with
  | nil => exact .inl ⟨t, h, rfl⟩
  | cons q rs ih =>
      simp only [crossWraps, crossWrap, List.foldr_cons, discPrunedFamily, List.mem_cons, List.mem_map,
        Prod.mk.injEq] at h
      rcases h with ⟨hd, ht⟩ | ⟨⟨δ', t'⟩, he, hd, ht⟩
      · exact .inr ⟨0, q, rfl, ht, hd⟩
      · change δ' = δ at hd
        subst δ'
        rcases ih he with ⟨u, hu, ht'⟩ | ⟨j, q', hq, ht', hd⟩
        · refine .inl ⟨u, hu, ?_⟩
          rw [← ht, List.length_cons, p36WrapSteps]
          simp [ht']
        · refine .inr ⟨j+1, q', hq, ?_, hd⟩
          rw [← ht, p36WrapSteps]
          simp [ht']

/-- Above the inner disc, recover the exact reference in the list. -/
theorem p36_crossWraps_decode (leaf : Disc Letter (Piece P) → Bool) (s : Bool)
    (Δ : Disc Letter (Piece P)) (rs : List (ℕ × Bool)) {δ : Disc Letter (Piece P)} {t : List Step}
    (h : (δ, t) ∈ discPrunedFamily leaf (crossWraps Cat ws s rs Δ)) (ht : t.length < 4 * rs.length) :
    let j := t.length / 4
    ∃ q, rs[j]? = some q ∧
      δ = crossWrap Cat ws s [(Cat.flatAddr ws q.1, q.2)] (crossWraps Cat ws s (rs.drop (j + 1)) Δ) := by
  rcases p36_crossWraps_source Cat ws leaf s Δ rs h with ⟨u, _, rfl⟩ | ⟨j, q, hq, rfl, hd⟩
  · rw [List.length_append, p36_wrapSteps_length] at ht
    omega
  · dsimp only
    rw [p36_wrapSteps_length, show 4 * j / 4 = j by omega]
    exact ⟨q, hq, hd⟩

/-- Below the stack, strip its four steps per block from the path. -/
theorem p36_crossWraps_inner (leaf : Disc Letter (Piece P) → Bool) (s : Bool)
    (Δ : Disc Letter (Piece P)) (rs : List (ℕ × Bool)) {δ : Disc Letter (Piece P)} {t : List Step}
    (h : (δ, t) ∈ discPrunedFamily leaf (crossWraps Cat ws s rs Δ)) (ht : 4 * rs.length ≤ t.length) :
    (δ, t.drop (4 * rs.length)) ∈ discPrunedFamily leaf Δ := by
  rcases p36_crossWraps_source Cat ws leaf s Δ rs h with ⟨u, hu, rfl⟩ | ⟨j, q, hq, rfl, _⟩
  · rw [← p36_wrapSteps_length, List.drop_left]
    exact hu
  · rw [p36_wrapSteps_length] at ht
    have hj := (List.getElem?_eq_some_iff.mp hq).choose
    omega

/-- For references in the program the expanded word is the oriented word of the block. -/
theorem p36_crossWraps_outer (leaf : Disc Letter (Piece P) → Bool) (s : Bool)
    (Δ : Disc Letter (Piece P)) (rs : List (ℕ × Bool)) (hr : ∀ q ∈ rs, q.1 < ws.length)
    {t : List Step} {U X : Word} {χ : Term Letter (Piece P)} {d : Disc Letter (Piece P)}
    (h : (Disc.wrap U X χ d, t) ∈ discPrunedFamily leaf (crossWraps Cat ws s rs Δ))
    (ht : t.length < 4 * rs.length) :
    ∃ q, rs[t.length / 4]? = some q ∧ q.1 < ws.length ∧ X = oflat Cat ws q.1 q.2 := by
  obtain ⟨q, hq, hd⟩ := p36_crossWraps_decode Cat ws leaf s Δ rs h ht
  have hq' := hr q (List.mem_of_getElem? hq)
  unfold crossWrap at hd
  refine ⟨q, hq, hq', (Disc.wrap.inj hd).2.1.trans ?_⟩
  simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, port_flat hq', oflat]

/-- Bounds on the program references need only that the program refers backwards. -/
theorem p36_refsCut_bound (hb : Backward ws) (f i : ℕ) (b : Bool) (cuts : List ℕ)
    (hi : i < ws.length) : ∀ q ∈ refsCut Cat ws f i b cuts, q.1 < ws.length := by
  induction f generalizing i b cuts with
  | zero => simp [refsCut, hi]
  | succ f ih =>
      intro q hq
      have base (he : q = (i, b)) : q.1 < ws.length := he ▸ hi
      rw [refsCut] at hq
      split at hq
      · cases hn : ws.getD i .empty with
        | empty | letter => rw [hn] at hq; exact base (List.mem_singleton.mp hq)
        | dual a =>
            rw [hn] at hq
            exact ih _ _ _ ((word_dual_of_split hb hi hn).2.trans hi) _ hq
        | cat l u =>
            obtain ⟨_, hl, hu⟩ := word_cat_of_split hb hi hn
            rw [hn] at hq
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hq
            · exact hq.elim (ih _ _ _ (hl.trans hi) q) (ih _ _ _ (hu.trans hi) q)
            · exact hq.elim (ih _ _ _ (hu.trans hi) q) (ih _ _ _ (hl.trans hi) q)
      · exact base (List.mem_singleton.mp hq)

/-- A nonempty outer wrap is addressed by the same index in the cut list
and the occurrence list. The occurrence still points to the original cup. -/
theorem p36_crossWraps_cup {K : RecordKit} {r : Record}
    (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
    (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
    {i o : ℕ} {b : Bool} (hi : i < r.program.length)
    (hcup : (o, CExpr.cup (Cat.flatAddr r.program i, b)) ∈ leavesFrom (Record.plusD Cat K r) 0)
    (cuts : List ℕ) (leaf : Disc Letter (Piece P) → Bool) {s : Bool} {Δ : Disc Letter (Piece P)}
    {t : List Step} {U X : Word} {χ : Term Letter (Piece P)} {d : Disc Letter (Piece P)}
    (h : (Disc.wrap U X χ d, t) ∈ discPrunedFamily leaf
      (crossWraps Cat r.program s (refsCut Cat r.program (i+1) i b cuts) Δ))
    (ht : t.length < 4 * (refsCut Cat r.program (i+1) i b cuts).length) (hne : X ≠ []) :
    let j := t.length / 4
    let D := Record.ribbonDiagram Cat K r
    ∃ (q : ℕ × Bool) (a : Occ), (refsCut Cat r.program (i+1) i b cuts)[j]? = some q ∧
      (wrapRefs Cat r o i b cuts)[j]? = some (q, a) ∧ q.1 < r.program.length ∧
      X = oflat Cat r.program q.1 q.2 ∧ Cat.flatAddr r.program q.1 < D.nNodes ∧
      a ∈ D.path (Cat.flatAddr r.program q.1) ∧
      a.2 = encB ⟨o, 0, 0, b⟩ ∧ a.1.length ≤ 2 * (i+1) ∧
      (Record.occOf Cat K r a).leaf = o ∧ (Record.occOf Cat K r a).port = 0 ∧
      (Record.occOf Cat K r a).rev = q.2 ∧
      X = portWordAt (Record.tws Cat K r) (Cat.flatAddr r.program q.1, q.2) := by
  obtain ⟨q, hq, hqi, hx⟩ := p36_crossWraps_outer Cat r.program leaf s Δ _
    (p36_refsCut_bound Cat r.program hb (i+1) i b cuts hi) h ht
  obtain ⟨a, hz, hlo, hp, ha', hlen, ho, hk, hrev, hw⟩ :=
    wrapRefs_get wl hf ha hb htr hcov hc hinv hflat hi hcup cuts hq (hx ▸ hne)
  exact ⟨q, a, hq, hz, hqi, hx, hlo, hp, ha', hlen, ho, hk, hrev, hx.trans hw⟩

/-- At a block of a split cup, the signed endpoint lies at the end of that
block within the original cup. The decoded offset need not vanish. -/
theorem p36_crossWraps_right {X : Word} {q : ℕ × Bool} {o : ℕ} {B : OccBlock}
    (ho : B.leaf = o) (hk : B.port = 0) (hrev : B.rev = q.2)
    (hw : X = portWordAt ws q) (hne : X ≠ []) :
    let j := if q.2 then 0 else X.length - 1
    j < (ws.word q.1).length ∧
      blockLetter ws q.1 B j = (o, B.off + (X.length - 1)) ∧
      X[X.length - 1]? = ((ws.word q.1)[j]?).map (fun a => (a.1, if q.2 then !a.2 else a.2)) := by
  obtain ⟨hj, _, hx⟩ := p36_wrapPort_right ws hw o hne
  refine ⟨hj, ?_, hx⟩
  have hL : X.length = (ws.word q.1).length := by rw [hw, length_portWordAt]
  simp only [blockLetter, ho, hk, hrev, zero_add]
  cases q.2 <;> simp
  omega


end SymPlGH.Paper.Section14Composite
