module

public import SymPlGH.Paper.Section14RecordPlusRunsChainEnds

@[expose] public section

attribute [local simp] Function.swap

/-!
# Greedy splicing of the pieces of a ribbon (Lemma 14.40, (R3))

The pieces of a ribbon are paths of occurrences (`chainPath`); splicing two of them at adjacent ends gives a path.
When the occurrences have at most two neighbours each (`Deg2`) and are connected (`Conn`), splicing the pieces of a
partition of the occurrences into paths whose inner occurrences have all their neighbours on their own path (`SpliceInv`)
ends with one path through all of them (`spliceChains_spec`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

section Splice

variable (adj : OccBlock → OccBlock → Bool) (base : PieceSrc → List OccBlock)

/-- The path of a piece: the path of its source, reversed when the piece is traversed reversed. -/
def piecePath (p : Piece) : List OccBlock := if p.flip then (base p.src).reverse else base p.src

/-- The path of a chain: the paths of its pieces in order. -/
def chainPath (C : Chain) : List OccBlock := C.1.flatMap (piecePath base)

theorem chainPath_rev (C : Chain) : chainPath base C.rev = (chainPath base C).reverse := by
  obtain ⟨l, a, b⟩ := C
  simp only [chainPath, Chain.rev]
  induction l with
  | nil => rfl
  | cons p l ih =>
      simp only [List.map_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.reverse_append, ih]
      congr 1
      unfold piecePath
      cases p.flip <;> simp

/-- **A chain is a path** of adjacent occurrences from its first end to its second. -/
def ChainOK (C : Chain) : Prop :=
  (chainPath base C).head? = some C.2.1 ∧ (chainPath base C).getLast? = some C.2.2 ∧
    (chainPath base C).IsChain fun x y => adj x y = true

/-- **The inner occurrences of a chain have all their neighbours on it.** -/
def ChainClosed (V : OccBlock → Prop) (C : Chain) : Prop :=
  ∀ v ∈ chainPath base C, v ≠ C.2.1 → v ≠ C.2.2 → ∀ w, V w → adj v w = true → w ∈ chainPath base C

/-- **The invariant of splicing**: the chains are paths whose inner occurrences have all their neighbours on them, and
their paths partition the occurrences `V`. -/
def SpliceInv (V : OccBlock → Prop) (cs : List Chain) : Prop :=
  (∀ C ∈ cs, ChainOK adj base C ∧ ChainClosed adj base V C) ∧ (cs.flatMap (chainPath base)).Nodup ∧
    ∀ v, V v ↔ v ∈ cs.flatMap (chainPath base)

/-- **At most two neighbours.** -/
def Deg2 (V : OccBlock → Prop) : Prop :=
  ∀ v w₁ w₂ w₃, V v → V w₁ → V w₂ → V w₃ → adj v w₁ = true → adj v w₂ = true → adj v w₃ = true →
    w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃

/-- **Connected.** -/
def Conn (V : OccBlock → Prop) : Prop :=
  ∀ v w, V v → V w → Relation.EqvGen (fun a b => V a ∧ V b ∧ adj a b = true) v w

/-- A symmetric adjacency. -/
def AdjSymm : Prop := ∀ x y, adj x y = adj y x

end Splice

section SpliceProofs

variable {adj : OccBlock → OccBlock → Bool} {base : PieceSrc → List OccBlock} {V : OccBlock → Prop}

theorem rev_fst (C : Chain) : C.rev.2.1 = C.2.2 := rfl
theorem rev_snd (C : Chain) : C.rev.2.2 = C.2.1 := rfl

theorem chainOK_rev (hs : AdjSymm adj) {C : Chain} (h : ChainOK adj base C) : ChainOK adj base C.rev := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [chainPath_rev, List.head?_reverse]; exact h2
  · rw [chainPath_rev, List.getLast?_reverse]; exact h1
  · rw [chainPath_rev, List.isChain_reverse]
    exact h3.imp fun x y hxy => by rw [hs]; exact hxy

theorem chainClosed_rev {C : Chain} (h : ChainClosed adj base V C) : ChainClosed adj base V C.rev := by
  intro v hv h1 h2 w hw hvw
  rw [chainPath_rev, List.mem_reverse] at hv ⊢
  exact h v hv h2 h1 w hw hvw

theorem last_nbr {R : OccBlock → OccBlock → Prop} {l : List OccBlock} {a b : OccBlock} (hh : l.head? = some a)
    (hl : l.getLast? = some b) (hc : l.IsChain R) (hnd : l.Nodup) (hab : a ≠ b) : ∃ u ∈ l, u ≠ b ∧ R u b := by
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.mp hl
  have hne : l' ≠ [] := by
    rintro rfl
    simp at hh
    exact hab hh.symm
  refine ⟨l'.getLast hne, List.mem_append_left _ (List.getLast_mem hne), ?_, ?_⟩
  · intro he
    have : b ∈ l' := he ▸ List.getLast_mem hne
    exact (List.nodup_append.mp hnd).2.2 b this b (List.mem_singleton_self _) rfl
  · exact (List.isChain_append.mp hc).2.2 _ (List.getLast?_eq_getLast hne) _ rfl

theorem head_nbr (hs : AdjSymm adj) {l : List OccBlock} {a b : OccBlock} (hh : l.head? = some a)
    (hl : l.getLast? = some b) (hc : l.IsChain fun x y => adj x y = true) (hnd : l.Nodup) (hab : a ≠ b) :
    ∃ u ∈ l, u ≠ a ∧ adj a u = true := by
  obtain ⟨u, hu, hne, hr⟩ := last_nbr (R := fun x y => adj x y = true) (l := l.reverse) (a := b) (b := a)
    (by rw [List.head?_reverse]; exact hl) (by rw [List.getLast?_reverse]; exact hh)
    (List.isChain_reverse.mpr (hc.imp fun x y h => by rw [hs]; exact h)) (List.nodup_reverse.mpr hnd)
    (Ne.symm hab)
  exact ⟨u, List.mem_reverse.mp hu, hne, by rw [hs]; exact hr⟩

theorem spliceTwo_spec {C D E : Chain} (h : spliceTwo adj C D = some E) :
    ∃ C' D', (C' = C ∨ C' = C.rev) ∧ (D' = D ∨ D' = D.rev) ∧ adj C'.2.2 D'.2.1 = true ∧
      E = (C'.1 ++ D'.1, C'.2.1, D'.2.2) := by
  unfold spliceTwo at h
  split at h
  · cases h; exact ⟨C, D, Or.inl rfl, Or.inl rfl, by assumption, rfl⟩
  split at h
  · cases h; exact ⟨C, D.rev, Or.inl rfl, Or.inr rfl, by assumption, rfl⟩
  split at h
  · cases h; exact ⟨C.rev, D, Or.inr rfl, Or.inl rfl, by assumption, rfl⟩
  split at h
  · cases h; exact ⟨C.rev, D.rev, Or.inr rfl, Or.inr rfl, by assumption, rfl⟩
  cases h

theorem spliceTwo_none {C D : Chain} (h : spliceTwo adj C D = none) :
    adj C.2.2 D.2.1 = false ∧ adj C.2.2 D.2.2 = false ∧ adj C.2.1 D.2.1 = false ∧ adj C.2.1 D.2.2 = false := by
  unfold spliceTwo at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  simp_all

theorem chainPath_mk (l₁ l₂ : List Piece) (a b : OccBlock) :
    chainPath base (l₁ ++ l₂, a, b) = l₁.flatMap (piecePath base) ++ l₂.flatMap (piecePath base) := by
  simp [chainPath, List.flatMap_append]

theorem chainPath_or (C C' : Chain) (h : C' = C ∨ C' = C.rev) :
    (chainPath base C').Perm (chainPath base C) ∧ ∀ v, v ∈ chainPath base C' ↔ v ∈ chainPath base C := by
  rcases h with rfl | rfl
  · exact ⟨List.Perm.refl _, fun _ => Iff.rfl⟩
  · rw [chainPath_rev]; exact ⟨List.reverse_perm _, fun _ => List.mem_reverse⟩

/-- **The splice of two chains of a partition is a chain.** -/
theorem spliceTwo_ok (hs : AdjSymm adj) (hd : Deg2 adj V) {C D E : Chain} (hC : ChainOK adj base C ∧ ChainClosed adj base V C)
    (hD : ChainOK adj base D ∧ ChainClosed adj base V D) (hnd : (chainPath base C ++ chainPath base D).Nodup)
    (hV : ∀ v, v ∈ chainPath base C ++ chainPath base D → V v) (h : spliceTwo adj C D = some E) :
    ChainOK adj base E ∧ ChainClosed adj base V E ∧
      (chainPath base E).Perm (chainPath base C ++ chainPath base D) := by
  obtain ⟨C', D', hC', hD', hadj, rfl⟩ := spliceTwo_spec h
  have okC : ChainOK adj base C' := by rcases hC' with rfl | rfl; exacts [hC.1, chainOK_rev hs hC.1]
  have OkD : ChainOK adj base D' := by rcases hD' with rfl | rfl; exacts [hD.1, chainOK_rev hs hD.1]
  have clC : ChainClosed adj base V C' := by rcases hC' with rfl | rfl; exacts [hC.2, chainClosed_rev hC.2]
  have clD : ChainClosed adj base V D' := by rcases hD' with rfl | rfl; exacts [hD.2, chainClosed_rev hD.2]
  obtain ⟨pC, mC⟩ := chainPath_or (base := base) C C' hC'
  obtain ⟨pD, mD⟩ := chainPath_or (base := base) D D' hD'
  have hpath : chainPath base (C'.1 ++ D'.1, C'.2.1, D'.2.2) = chainPath base C' ++ chainPath base D' :=
    chainPath_mk _ _ _ _
  have hperm : (chainPath base C' ++ chainPath base D').Perm (chainPath base C ++ chainPath base D) :=
    List.Perm.append pC pD
  have hnd' : (chainPath base C' ++ chainPath base D').Nodup := hperm.nodup_iff.mpr hnd
  have hV' : ∀ v, v ∈ chainPath base C' ++ chainPath base D' → V v := fun v hv => hV v (hperm.subset hv)
  have hdisj : ∀ v, v ∈ chainPath base C' → v ∈ chainPath base D' → False := fun v h1 h2 =>
    (List.nodup_append.mp hnd').2.2 v h1 v h2 rfl
  obtain ⟨h1C, h2C, h3C⟩ := okC
  obtain ⟨h1D, h2D, h3D⟩ := OkD
  have neC : chainPath base C' ≠ [] := by intro h; rw [h] at h1C; cases h1C
  have neD : chainPath base D' ≠ [] := by intro h; rw [h] at h1D; cases h1D
  have memLC : C'.2.2 ∈ chainPath base C' := List.mem_of_getLast? h2C
  have memHD : D'.2.1 ∈ chainPath base D' := List.mem_of_mem_head? h1D
  refine ⟨⟨?_, ?_, ?_⟩, ?_, by rw [hpath]; exact hperm⟩
  · rw [hpath, List.head?_append_of_ne_nil _ neC]; exact h1C
  · rw [hpath, List.getLast?_append_of_ne_nil _ neD]; exact h2D
  · rw [hpath]
    refine List.IsChain.append h3C h3D ?_
    intro x hx y hy
    rw [h2C] at hx; rw [h1D] at hy
    cases hx; cases hy; exact hadj
  · intro v hv hv1 hv2 w hw hvw
    rw [hpath] at hv ⊢
    simp only at hv1 hv2
    rcases List.mem_append.mp hv with hv | hv
    · by_cases hl : v = C'.2.2
      · subst hl
        obtain ⟨u, hu, hne, hr⟩ := last_nbr h1C h2C h3C (List.nodup_append.mp hnd').1 (Ne.symm hv1)
        have hu' : adj C'.2.2 u = true := by rw [hs]; exact hr
        rcases hd _ u D'.2.1 w (hV' _ (List.mem_append_left _ hv)) (hV' _ (List.mem_append_left _ hu))
            (hV' _ (List.mem_append_right _ memHD)) hw hu' hadj hvw with e | e | e
        · exact absurd (e ▸ memHD) (fun h => hdisj u hu h)
        · exact List.mem_append_left _ (e ▸ hu)
        · exact List.mem_append_right _ (e ▸ memHD)
      · exact List.mem_append_left _ (clC v hv hv1 hl w hw hvw)
    · by_cases hf : v = D'.2.1
      · subst hf
        obtain ⟨u, hu, hne, hr⟩ := head_nbr hs h1D h2D h3D (List.nodup_append.mp hnd').2.1
          (fun e => hv2 e)
        have hc' : adj D'.2.1 C'.2.2 = true := by rw [hs]; exact hadj
        rcases hd _ u C'.2.2 w (hV' _ (List.mem_append_right _ hv)) (hV' _ (List.mem_append_right _ hu))
            (hV' _ (List.mem_append_left _ memLC)) hw hr hc' hvw with e | e | e
        · exact absurd (e ▸ memLC) (fun h => hdisj _ h hu)
        · exact List.mem_append_right _ (e ▸ hu)
        · exact List.mem_append_left _ (e ▸ memLC)
      · exact List.mem_append_right _ (clD v hv hf hv2 w hw hvw)

theorem spliceFirst_none_iff {C : Chain} : ∀ {rest : List Chain},
    spliceFirst adj C rest = none ↔ ∀ D ∈ rest, spliceTwo adj C D = none
  | [] => by simp [spliceFirst]
  | D :: rest => by
      simp only [spliceFirst, List.mem_cons, forall_eq_or_imp]
      cases h : spliceTwo adj C D with
      | some E => simp
      | none => simp [spliceFirst_none_iff (rest := rest)]

theorem spliceFirst_some {C : Chain} : ∀ {rest cs : List Chain}, spliceFirst adj C rest = some cs →
    cs.length = rest.length ∧ ∃ D E pre post, rest = pre ++ D :: post ∧ spliceTwo adj C D = some E ∧
      cs = pre ++ E :: post
  | [], _, h => by simp [spliceFirst] at h
  | D :: rest, cs, h => by
      simp only [spliceFirst] at h
      cases hD : spliceTwo adj C D with
      | some E =>
          rw [hD] at h; cases h
          exact ⟨rfl, D, E, [], rest, rfl, hD, rfl⟩
      | none =>
          rw [hD] at h
          obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨hl, D', E, pre, post, rfl, hE, rfl⟩ := spliceFirst_some h'
          exact ⟨by simp [hl], D', E, D :: pre, post, rfl, hE, rfl⟩

theorem blocksPerm_of_count {l l' : List OccBlock} (h : ∀ a, l.count a = l'.count a) : l.Perm l' :=
  List.perm_iff_count.mpr h

/-- **One splice keeps the invariant.** -/
theorem spliceFirst_inv (hs : AdjSymm adj) (hd : Deg2 adj V) {C : Chain} {rest cs : List Chain}
    (hI : SpliceInv adj base V (C :: rest)) (h : spliceFirst adj C rest = some cs) : SpliceInv adj base V cs := by
  obtain ⟨-, D, E, pre, post, rfl, hE, rfl⟩ := spliceFirst_some h
  obtain ⟨hok, hnd, hcov⟩ := hI
  have hP : ((C :: (pre ++ D :: post)).flatMap (chainPath base)).Perm
      ((chainPath base C ++ chainPath base D) ++ (pre.flatMap (chainPath base) ++ post.flatMap (chainPath base))) :=
    blocksPerm_of_count fun a => by simp only [List.flatMap_cons, List.flatMap_append, List.count_append]; omega
  have hCD : (chainPath base C ++ chainPath base D).Nodup := (List.nodup_append.mp (hP.nodup_iff.mp hnd)).1
  have hVCD : ∀ v, v ∈ chainPath base C ++ chainPath base D → V v := fun v hv =>
    (hcov v).mpr (hP.symm.subset (List.mem_append_left _ hv))
  obtain ⟨okE, clE, pE⟩ := spliceTwo_ok hs hd (hok C (by simp)) (hok D (by simp)) hCD hVCD hE
  have hP' : ((pre ++ E :: post).flatMap (chainPath base)).Perm
      ((C :: (pre ++ D :: post)).flatMap (chainPath base)) := by
    refine List.Perm.trans ?_ hP.symm
    have h2 : ((pre ++ E :: post).flatMap (chainPath base)).Perm
        (chainPath base E ++ (pre.flatMap (chainPath base) ++ post.flatMap (chainPath base))) :=
      blocksPerm_of_count fun a => by simp only [List.flatMap_cons, List.flatMap_append, List.count_append]; omega
    exact h2.trans (List.Perm.append_right _ pE)
  refine ⟨?_, hP'.nodup_iff.mpr hnd, fun v => (hcov v).trans hP'.mem_iff.symm⟩
  intro X hX
  rcases List.mem_append.mp hX with hX | hX
  · exact hok X (by simp [hX])
  · rcases List.mem_cons.mp hX with rfl | hX
    · exact ⟨okE, clE⟩
    · exact hok X (by simp [hX])

/-- **When no other chain has an end adjacent to an end of the first, the first is the only chain.** -/
theorem rest_nil_of_none (hs : AdjSymm adj) (hc : Conn adj V) {C : Chain} {rest : List Chain}
    (hI : SpliceInv adj base V (C :: rest)) (h : ∀ D ∈ rest, spliceTwo adj C D = none) : rest = [] := by
  obtain ⟨hok, hnd, hcov⟩ := hI
  have hdisj : ∀ D ∈ rest, ∀ v, v ∈ chainPath base C → v ∈ chainPath base D → False := by
    intro D hD v h1 h2
    rw [List.flatMap_cons] at hnd
    exact (List.nodup_append.mp hnd).2.2 v h1 v (List.mem_flatMap.mpr ⟨D, hD, h2⟩) rfl
  have step : ∀ a b, V a → V b → adj a b = true → a ∈ chainPath base C → b ∈ chainPath base C := by
    intro a b ha hb hab haC
    by_cases hend : a = C.2.1 ∨ a = C.2.2
    · have hbm := (hcov b).mp hb
      rw [List.flatMap_cons] at hbm
      rcases List.mem_append.mp hbm with hbC | hbR
      · exact hbC
      · obtain ⟨D, hD, hbD⟩ := List.mem_flatMap.mp hbR
        exfalso
        by_cases hbend : b = D.2.1 ∨ b = D.2.2
        · obtain ⟨n1, n2, n3, n4⟩ := spliceTwo_none (h D hD)
          rcases hend with rfl | rfl <;> rcases hbend with rfl | rfl <;> simp_all
        · simp only [not_or] at hbend
          have := (hok D (by simp [hD])).2 b hbD hbend.1 hbend.2 a ha (by rw [hs]; exact hab)
          exact hdisj D hD a haC this
    · simp only [not_or] at hend
      exact (hok C (by simp)).2 a haC hend.1 hend.2 b hb hab
  have closed : ∀ a b, Relation.EqvGen (fun a b => V a ∧ V b ∧ adj a b = true) a b →
      (a ∈ chainPath base C ↔ b ∈ chainPath base C) := by
    intro a b hab
    induction hab with
    | rel a b h => exact ⟨step a b h.1 h.2.1 h.2.2, step b a h.2.1 h.1 (by rw [hs]; exact h.2.2)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  cases rest with
  | nil => rfl
  | cons D rest' =>
      exfalso
      obtain ⟨h1C, -, -⟩ := (hok C (by simp)).1
      obtain ⟨h1D, -, -⟩ := (hok D (by simp)).1
      have haC : C.2.1 ∈ chainPath base C := List.mem_of_mem_head? h1C
      have hbD : D.2.1 ∈ chainPath base D := List.mem_of_mem_head? h1D
      have hVa : V C.2.1 := (hcov _).mpr (by simp [List.flatMap_cons, haC])
      have hVb : V D.2.1 := (hcov _).mpr (by
        rw [List.flatMap_cons, List.flatMap_cons]
        exact List.mem_append_right _ (List.mem_append_left _ hbD))
      exact hdisj D (by simp) _ ((closed _ _ (hc _ _ hVa hVb)).mp haC) hbD

theorem spliceChains_nil (adj : OccBlock → OccBlock → Bool) : ∀ n, spliceChains adj n [] = []
  | 0 => rfl
  | _ + 1 => rfl

/-- **Greedy splicing ends with one chain through all the occurrences.** -/
theorem spliceChains_spec (hs : AdjSymm adj) (hd : Deg2 adj V) (hc : Conn adj V) :
    ∀ (n : ℕ) (cs : List Chain), cs ≠ [] → cs.length ≤ n → SpliceInv adj base V cs →
      ∃ C, spliceChains adj n cs = [C] ∧ SpliceInv adj base V [C]
  | 0, cs, hne, hl, _ => by
      cases cs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hl
  | n + 1, [], hne, _, _ => absurd rfl hne
  | n + 1, C :: rest, _, hl, hI => by
      simp only [spliceChains]
      cases h : spliceFirst adj C rest with
      | some cs =>
          have hlen := (spliceFirst_some h).1
          obtain ⟨-, D, E, pre, post, -, -, rfl⟩ := spliceFirst_some h
          exact spliceChains_spec hs hd hc n _ (by simp) (by simp at hl hlen ⊢; omega) (spliceFirst_inv hs hd hI h)
      | none =>
          have := rest_nil_of_none hs hc hI (spliceFirst_none_iff.mp h)
          subst this
          exact ⟨C, by rw [spliceChains_nil], hI⟩

/-- The sources of the pieces of a list of chains. -/
def chainSrcs (cs : List Chain) : List PieceSrc := cs.flatMap fun C => C.1.map Piece.src

theorem rev_srcs (C : Chain) : (C.rev.1.map Piece.src).Perm (C.1.map Piece.src) := by
  simp only [Chain.rev, List.map_reverse, List.map_map]
  exact (List.reverse_perm _).trans (by simp [Function.comp_def])

theorem spliceTwo_srcs {C D E : Chain} (h : spliceTwo adj C D = some E) :
    (E.1.map Piece.src).Perm (C.1.map Piece.src ++ D.1.map Piece.src) := by
  obtain ⟨C', D', hC', hD', -, rfl⟩ := spliceTwo_spec h
  simp only [List.map_append]
  refine List.Perm.append ?_ ?_
  · rcases hC' with rfl | rfl; exacts [List.Perm.refl _, rev_srcs C]
  · rcases hD' with rfl | rfl; exacts [List.Perm.refl _, rev_srcs D]

theorem spliceFirst_srcs {C : Chain} {rest cs : List Chain} (h : spliceFirst adj C rest = some cs) :
    (chainSrcs cs).Perm (chainSrcs (C :: rest)) := by
  obtain ⟨-, D, E, pre, post, rfl, hE, rfl⟩ := spliceFirst_some h
  have hs := spliceTwo_srcs hE
  simp only [chainSrcs, List.flatMap_append, List.flatMap_cons]
  have : ∀ (a b c d e : List PieceSrc), b.Perm (d ++ e) → (a ++ (b ++ c)).Perm (d ++ (a ++ (e ++ c))) := by
    intro a b c d e hb
    refine (List.Perm.append_left a (List.Perm.append_right c hb)).trans ?_
    exact List.perm_iff_count.mpr fun x => by simp only [List.count_append]; omega
  exact this _ _ _ _ _ hs

/-- **Splicing keeps every piece.** -/
theorem spliceChains_srcs : ∀ (n : ℕ) (cs : List Chain), (chainSrcs (spliceChains adj n cs)).Perm (chainSrcs cs)
  | 0, cs => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | n + 1, C :: rest => by
      simp only [spliceChains]
      cases h : spliceFirst adj C rest with
      | some cs => exact (spliceChains_srcs n cs).trans (spliceFirst_srcs h)
      | none =>
          simp only [chainSrcs, List.flatMap_cons] at *
          exact List.Perm.append_left _ (spliceChains_srcs n rest)

end SpliceProofs

end SymPlGH.Paper.Section14Record
