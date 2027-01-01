module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChain

/-!
# Tracing the letters of a chain of placed cups

In an expression with a chain of placed cups every letter of an identity of a placed cup is joined to the letter of
the target before that cup at its place. Following these joins back (`PlusCatalogue.traceR`) takes every letter to a
letter of the original expression (`.inl`) or to a letter of a cup, or a letter that is no identity letter (`.inr`).
Two letters joined at a placed cup trace to the same letter (`traceR_chainJoin`), a letter of the original expression
traces to itself (`traceR_old`), and every letter lies on one run with the letter that it traces to
(`traceR_linked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws W : WordProgram)

/-- **An expression with placed cups**, the last placed first. -/
def cupChainR (x : CExpr P.R.signature) : List CupData → CExpr P.R.signature
  | [] => x
  | s :: ss => .comp (cupChainR x ss) (Cat.cupStepM ws s.1 s.2.1 s.2.2)

theorem chainE_eq_cupChainR (x : CExpr P.R.signature) : ∀ ss : List CupData,
    Cat.chainE ws x ss = Cat.cupChainR ws x ss.reverse := by
  intro ss
  induction ss using List.reverseRecOn with
  | nil => rfl
  | append_singleton ss s ih => rw [chainE_snoc, ih, List.reverse_append]; rfl

/-- The letters of the source of a placed cup. -/
def cupSrcLetters (E : CExpr P.R.signature) (s : CupData) : List (ℕ × ℕ) :=
  (runSrc W (Cat.cupStepM ws s.1 s.2.1 s.2.2) (leafCount E)).map Prod.fst

/-- **The letter that a letter of an expression with placed cups traces to**: a letter of an identity of a placed cup
goes to the letter of the target before that cup at its place, and on; `.inl` a letter of the original expression,
`.inr` a letter that is no letter of an identity (a letter of a cup). -/
def traceR (x : CExpr P.R.signature) : List CupData → ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)
  | [], u => .inl u
  | s :: ss, u =>
      if u.1 < leafCount (Cat.cupChainR ws x ss) then traceR x ss u
      else if u ∈ Cat.cupSrcLetters ws W (Cat.cupChainR ws x ss) s then
        match (runTgt W (Cat.cupChainR ws x ss) 0)[(Cat.cupSrcLetters ws W (Cat.cupChainR ws x ss) s).idxOf u]? with
        | some vb => traceR x ss vb.1
        | none => .inr u
      else .inr u

variable {Cat ws}

/-! ## The letters of identities -/

theorem idPorts_letters (ps : List (ℕ × Bool)) (o : ℕ) :
    ((runTgt W (Cat.idPorts ws ps) o).map Prod.fst).Nodup ∧
      ∀ u ∈ (runTgt W (Cat.idPorts ws ps) o).map Prod.fst, o ≤ u.1 ∧ u.1 < o + leafCount (Cat.idPorts ws ps) := by
  induction ps generalizing o with
  | nil =>
      refine ⟨?_, ?_⟩ <;> simp only [idPorts, runTgt, lettersAt, leafCount, List.map_map]
      · exact List.nodup_range.map (fun a b h => by simpa using h)
      · intro u hu; simp only [List.mem_map, List.mem_range, Function.comp] at hu
        obtain ⟨i, -, rfl⟩ := hu; simp
  | cons p ps ih =>
      cases ps with
      | nil =>
          refine ⟨?_, ?_⟩ <;> simp only [idPorts, runTgt, lettersAt, leafCount, List.map_map]
          · exact List.nodup_range.map (fun a b h => by simpa using h)
          · intro u hu; simp only [List.mem_map, List.mem_range, Function.comp] at hu
            obtain ⟨i, -, rfl⟩ := hu; simp
      | cons q qs =>
          obtain ⟨h1, h2⟩ := ih (o + 1)
          have hl : leafCount (Cat.idPorts ws (p :: q :: qs)) = 1 + leafCount (Cat.idPorts ws (q :: qs)) := by
            simp [idPorts, leafCount]
          have e : runTgt W (Cat.idPorts ws (p :: q :: qs)) o =
              lettersAt o (portWordAt W p).length false ++ runTgt W (Cat.idPorts ws (q :: qs)) (o + 1) := by
            simp [idPorts, runTgt, leafCount]
          rw [e, hl, List.map_append]
          refine ⟨List.nodup_append.mpr ⟨?_, h1, ?_⟩, ?_⟩
          · simp only [lettersAt, List.map_map, Function.comp]
            exact List.nodup_range.map fun a b h => by simpa using h
          · intro a ha b hb hab
            simp only [lettersAt, List.map_map, Function.comp, List.mem_map, List.mem_range] at ha
            obtain ⟨i, -, rfl⟩ := ha
            have := (h2 b hb).1
            subst hab
            simp at this
          · intro u hu
            rcases List.mem_append.mp hu with hu | hu
            · simp only [lettersAt, List.map_map, Function.comp, List.mem_map, List.mem_range] at hu
              obtain ⟨i, -, rfl⟩ := hu
              simp only; omega
            · have := h2 u hu; omega

theorem cupSrcLetters_spec (E : CExpr P.R.signature) (s : CupData) :
    (Cat.cupSrcLetters ws W E s).Nodup ∧ ∀ u ∈ Cat.cupSrcLetters ws W E s, leafCount E ≤ u.1 := by
  unfold cupSrcLetters
  rw [runSrc_cupStepM, List.map_append]
  obtain ⟨a1, a2⟩ := idPorts_letters (Cat := Cat) (ws := ws) W s.1 (leafCount E)
  obtain ⟨b1, b2⟩ := idPorts_letters (Cat := Cat) (ws := ws) W s.2.2 (leafCount E + leafCount (Cat.idPorts ws s.1) + 1)
  refine ⟨List.nodup_append.mpr ⟨a1, b1, ?_⟩, ?_⟩
  · intro a ha b hb hab
    subst hab
    have := (a2 a ha).2; have := (b2 a hb).1; omega
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact (a2 u hu).1
    · have := (b2 u hu).1; omega

theorem idxOf_of_getElem? {α : Type} [DecidableEq α] : ∀ {l : List α} {k : ℕ} {a : α}, l.Nodup → l[k]? = some a →
    l.idxOf a = k
  | [], k, a, _, h => by simp at h
  | b :: l, 0, a, _, h => by simp at h; subst h; simp
  | b :: l, k + 1, a, hnd, h => by
      simp only [List.getElem?_cons_succ] at h
      have hne : a ≠ b := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_of_getElem? h)
      rw [List.idxOf_cons_ne _ hne.symm, idxOf_of_getElem? (List.nodup_cons.mp hnd).2 h]

/-! ## Tracing -/

theorem leafCount_cupChainR_le (x : CExpr P.R.signature) : ∀ (ss₁ ss₂ : List CupData),
    leafCount (Cat.cupChainR ws x ss₂) ≤ leafCount (Cat.cupChainR ws x (ss₁ ++ ss₂))
  | [], _ => le_refl _
  | s :: ss₁, ss₂ => by
      have := leafCount_cupChainR_le x ss₁ ss₂
      simp only [List.cons_append, cupChainR, leafCount]; omega

/-- **A letter of an earlier expression traces as there.** -/
theorem traceR_append (x : CExpr P.R.signature) : ∀ (ss₁ ss₂ : List CupData) (u : ℕ × ℕ),
    u.1 < leafCount (Cat.cupChainR ws x ss₂) → Cat.traceR ws W x (ss₁ ++ ss₂) u = Cat.traceR ws W x ss₂ u
  | [], _, _, _ => rfl
  | s :: ss₁, ss₂, u, hu => by
      have := leafCount_cupChainR_le (Cat := Cat) (ws := ws) x ss₁ ss₂
      simp only [List.cons_append, traceR, if_pos (show u.1 < leafCount (Cat.cupChainR ws x (ss₁ ++ ss₂)) by omega)]
      exact traceR_append x ss₁ ss₂ u hu

theorem leafCount_x_le (x : CExpr P.R.signature) (ss : List CupData) :
    leafCount x ≤ leafCount (Cat.cupChainR ws x ss) := by
  have := leafCount_cupChainR_le (Cat := Cat) (ws := ws) x ss []
  simpa [cupChainR] using this

/-- **A letter of the original expression traces to itself.** -/
theorem traceR_old (x : CExpr P.R.signature) (ss : List CupData) (u : ℕ × ℕ) (hu : u.1 < leafCount x) :
    Cat.traceR ws W x ss u = .inl u := by
  have := traceR_append (Cat := Cat) (ws := ws) W x ss [] u (by simpa [cupChainR] using hu)
  rw [List.append_nil] at this
  rw [this]; rfl

/-- The letters of the target of an expression lie on its leaves. -/
theorem runTgt_lt : ∀ (c : CExpr P.R.signature) (o : ℕ), ∀ vb ∈ runTgt W c o, vb.1.1 < o + leafCount c
  | .comp f g, o, vb, h => by
      simp only [runTgt] at h; have := runTgt_lt g _ vb h; simp only [leafCount]; omega
  | .tensor f g, o, vb, h => by
      simp only [runTgt, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := runTgt_lt f o vb h; omega
      · have := runTgt_lt g _ vb h; omega
  | .occ _, o, vb, h => by simp [runTgt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .read _, o, vb, h => by simp [runTgt] at h; subst h; simp [leafCount]
  | .select _, o, vb, h => by simp [runTgt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .table _ _ _, o, vb, h => by simp [runTgt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .identity _, o, vb, h => by simp [runTgt, lettersAt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .cup _, o, vb, h => by
      simp [runTgt, lettersAt] at h
      rcases h with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> simp [leafCount]
  | .cap _, o, vb, h => by simp [runTgt] at h

/-- **Two letters joined at a placed cup trace to the same letter.** -/
theorem traceR_step (x : CExpr P.R.signature) (ss : List CupData) (s : CupData) {k : ℕ} {u v : ℕ × ℕ} {a b : Bool}
    (hu : (runTgt W (Cat.cupChainR ws x ss) 0)[k]? = some (u, a))
    (hv : (runSrc W (Cat.cupStepM ws s.1 s.2.1 s.2.2) (leafCount (Cat.cupChainR ws x ss)))[k]? = some (v, b)) :
    Cat.traceR ws W x (s :: ss) v = Cat.traceR ws W x ss u := by
  obtain ⟨hnd, hge⟩ := cupSrcLetters_spec (Cat := Cat) (ws := ws) W (Cat.cupChainR ws x ss) s
  have hk : k < (runSrc W (Cat.cupStepM ws s.1 s.2.1 s.2.2) (leafCount (Cat.cupChainR ws x ss))).length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hv; cases hv
  have hvmem : v ∈ Cat.cupSrcLetters ws W (Cat.cupChainR ws x ss) s := by
    unfold cupSrcLetters
    exact List.mem_map.mpr ⟨(v, b), List.mem_of_getElem? hv, rfl⟩
  have hidx : (Cat.cupSrcLetters ws W (Cat.cupChainR ws x ss) s).idxOf v = k := by
    have hget : (Cat.cupSrcLetters ws W (Cat.cupChainR ws x ss) s)[k]? = some v := by
      unfold cupSrcLetters; rw [List.getElem?_map, hv]; rfl
    exact idxOf_of_getElem? hnd hget
  have hnot : ¬ v.1 < leafCount (Cat.cupChainR ws x ss) := by have := hge v hvmem; omega
  simp only [traceR, if_neg hnot, if_pos hvmem, hidx, hu]

/-- **Joined letters of a chain of placed cups trace to the same letter.** -/
theorem traceR_chainJoin (x : CExpr P.R.signature) (ss : List CupData) {u v : ℕ × ℕ} {φ : Bool}
    (h : ChainJoin Cat ws W x ss u v φ) :
    Cat.traceR ws W x ss.reverse v = Cat.traceR ws W x ss.reverse u := by
  obtain ⟨ss₁, s, ss₂, rfl, k, a, b, hu, hv, -⟩ := h
  rw [chainE_eq_cupChainR] at hu hv
  have hul : u.1 < leafCount (Cat.cupChainR ws x ss₁.reverse) := by
    have := runTgt_lt W _ 0 (u, a) (List.mem_of_getElem? hu); simpa using this
  have hvl : v.1 < leafCount (Cat.cupChainR ws x (s :: ss₁.reverse)) := by
    have := cupSrcLetters_spec (Cat := Cat) (ws := ws) W (Cat.cupChainR ws x ss₁.reverse) s
    have hv' : (v, b) ∈ runSrc W (Cat.cupStepM ws s.1 s.2.1 s.2.2) (leafCount (Cat.cupChainR ws x ss₁.reverse)) :=
      List.mem_of_getElem? hv
    have hsrc := runSrc_lt (Cat.cupStepM ws s.1 s.2.1 s.2.2) _ (v, b) hv'
    simp only [cupChainR, leafCount]; omega
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    traceR_append W x _ _ v hvl, traceR_append W x _ _ u (by
      have := leafCount_cupChainR_le (Cat := Cat) (ws := ws) x [s] ss₁.reverse
      simp only [List.singleton_append] at this; omega),
    traceR_step W x ss₁.reverse s hu hv]
  simp only [traceR, if_pos hul]
where
  /-- The letters of the source of an expression lie on its leaves. -/
  runSrc_lt : ∀ (c : CExpr P.R.signature) (o : ℕ), ∀ vb ∈ runSrc W c o, vb.1.1 < o + leafCount c
    | .comp f g, o, vb, h => by
        simp only [runSrc] at h; have := runSrc_lt f o vb h; simp only [leafCount]; omega
    | .tensor f g, o, vb, h => by
        simp only [runSrc, List.mem_append] at h
        simp only [leafCount]
        rcases h with h | h
        · have := runSrc_lt f o vb h; omega
        · have := runSrc_lt g _ vb h; omega
    | .occ _, o, vb, h => by simp [runSrc, lettersAt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
    | .read _, o, vb, h => by simp [runSrc, lettersAt] at h; subst h; simp [leafCount]
    | .select _, o, vb, h => by simp [runSrc, lettersAt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
    | .table _ _ _, o, vb, h => by simp [runSrc, lettersAt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
    | .identity _, o, vb, h => by simp [runSrc, lettersAt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
    | .cup _, o, vb, h => by simp [runSrc] at h
    | .cap _, o, vb, h => by
        simp [runSrc, lettersAt] at h
        rcases h with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> simp [leafCount]

theorem runLinked_mono_comp (f g : CExpr P.R.signature) {u v : ℕ × ℕ}
    (h : Relation.EqvGen (fun a b => ∃ φ, RunJoins W f 0 a b φ) u v) :
    Relation.EqvGen (fun a b => ∃ φ, RunJoins W (.comp f g) 0 a b φ) u v := by
  induction h with
  | rel a b hab => obtain ⟨φ, hφ⟩ := hab; exact Relation.EqvGen.rel _ _ ⟨φ, Or.inl hφ⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **Every letter lies on one run with the letter it traces to.** -/
theorem traceR_linked (x : CExpr P.R.signature) : ∀ (ss : List CupData) (u : ℕ × ℕ),
    Relation.EqvGen (fun a b => ∃ φ, RunJoins W (Cat.cupChainR ws x ss) 0 a b φ) u
      (Sum.elim id id (Cat.traceR ws W x ss u))
  | [], u => Relation.EqvGen.refl _
  | s :: ss, u => by
      simp only [traceR]
      split_ifs with h1 h2
      · exact runLinked_mono_comp W _ _ (traceR_linked x ss u)
      · split
        · next vb hvb =>
          have hk := List.idxOf_lt_length_iff.mpr h2
          have hget : (Cat.cupSrcLetters ws W (Cat.cupChainR ws x ss) s)[(Cat.cupSrcLetters ws W (Cat.cupChainR ws x ss) s).idxOf u]? = some u :=
            by rw [List.getElem?_eq_getElem hk, List.getElem_idxOf]
          generalize (Cat.cupSrcLetters ws W (Cat.cupChainR ws x ss) s).idxOf u = i at hget hvb
          have hget2 : ((runSrc W (Cat.cupStepM ws s.1 s.2.1 s.2.2) (leafCount (Cat.cupChainR ws x ss)))[i]?).map Prod.fst
              = some u := by rw [← List.getElem?_map]; exact hget
          cases hsrc : (runSrc W (Cat.cupStepM ws s.1 s.2.1 s.2.2) (leafCount (Cat.cupChainR ws x ss)))[i]? with
          | none => rw [hsrc] at hget2; cases hget2
          | some ub =>
            rw [hsrc] at hget2
            simp only [Option.map_some, Option.some.injEq] at hget2
            have hj : RunJoins W (Cat.cupChainR ws x (s :: ss)) 0 vb.1 u (vb.2 != ub.2) := by
              simp only [cupChainR, RunJoins, Nat.zero_add]
              exact Or.inr (Or.inr ⟨i, vb.2, ub.2, hvb, by rw [hsrc, ← hget2], rfl⟩)
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨_, hj⟩))
              (runLinked_mono_comp W _ _ (traceR_linked x ss vb.1))
        · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.refl _

variable (Cat ws) in
/-- The letters of the cup of a placed cup. -/
def cupLetters (E : CExpr P.R.signature) (s : CupData) : List ((ℕ × ℕ) × Bool) :=
  lettersAt (leafCount E + leafCount (Cat.idPorts ws s.1)) (portWordAt W s.2.1).length false ++
    (lettersAt (leafCount E + leafCount (Cat.idPorts ws s.1)) (portWordAt W s.2.1).length true).reverse

theorem runTgt_cupChainR_cons (x : CExpr P.R.signature) (ss : List CupData) (s : CupData) :
    runTgt W (Cat.cupChainR ws x (s :: ss)) 0 = runTgt W (Cat.idPorts ws s.1) (leafCount (Cat.cupChainR ws x ss)) ++
      Cat.cupLetters ws W (Cat.cupChainR ws x ss) s ++
      runTgt W (Cat.idPorts ws s.2.2) (leafCount (Cat.cupChainR ws x ss) + leafCount (Cat.idPorts ws s.1) + 1) := by
  simp only [cupChainR, runTgt, Nat.zero_add, cupLetters]
  rw [runTgt_cupStepM, List.append_assoc]

/-- **The target of an expression with one more placed cup, traced**: the letters before the cut and after it trace as
the letters of the target before, the letters of the cup to themselves. -/
theorem traceR_runTgt_cons (x : CExpr P.R.signature) (ss : List CupData) (s : CupData)
    (hlen : (runTgt W (Cat.idPorts ws s.1) (leafCount (Cat.cupChainR ws x ss))).length +
      (runTgt W (Cat.idPorts ws s.2.2) (leafCount (Cat.cupChainR ws x ss) + leafCount (Cat.idPorts ws s.1) + 1)).length =
      (runTgt W (Cat.cupChainR ws x ss) 0).length) :
    (runTgt W (Cat.cupChainR ws x (s :: ss)) 0).map (fun vb => Cat.traceR ws W x (s :: ss) vb.1) =
      ((runTgt W (Cat.cupChainR ws x ss) 0).take (runTgt W (Cat.idPorts ws s.1) (leafCount (Cat.cupChainR ws x ss))).length).map
          (fun vb => Cat.traceR ws W x ss vb.1) ++
        (Cat.cupLetters ws W (Cat.cupChainR ws x ss) s).map (fun vb => Sum.inr vb.1) ++
        ((runTgt W (Cat.cupChainR ws x ss) 0).drop
          (runTgt W (Cat.idPorts ws s.1) (leafCount (Cat.cupChainR ws x ss))).length).map
          (fun vb => Cat.traceR ws W x ss vb.1) := by
  rw [runTgt_cupChainR_cons, List.map_append, List.map_append]
  set n := leafCount (Cat.cupChainR ws x ss)
  set IA := runTgt W (Cat.idPorts ws s.1) n
  set IB := runTgt W (Cat.idPorts ws s.2.2) (n + leafCount (Cat.idPorts ws s.1) + 1)
  set T := runTgt W (Cat.cupChainR ws x ss) 0
  have hsrc : runSrc W (Cat.cupStepM ws s.1 s.2.1 s.2.2) n = IA ++ IB := runSrc_cupStepM W s.1 s.2.1 s.2.2 n
  have hstep : ∀ k (hk : k < (IA ++ IB).length), Cat.traceR ws W x (s :: ss) ((IA ++ IB)[k]).1 =
      Cat.traceR ws W x ss (T[k]'(by rw [← hlen]; simpa using hk)).1 := by
    intro k hk
    exact traceR_step W x ss s (a := (T[k]'(by rw [← hlen]; simpa using hk)).2) (b := ((IA ++ IB)[k]).2)
      (by rw [List.getElem?_eq_getElem]) (by rw [hsrc, List.getElem?_eq_getElem])
  congr 1
  congr 1
  · apply List.ext_getElem
    · simp only [List.length_map, List.length_take]; omega
    · intro k h1 h2
      simp only [List.getElem_map, List.getElem_take]
      have hk : k < (IA ++ IB).length := by simp only [List.length_map] at h1; simp; omega
      have := hstep k hk
      rw [List.getElem_append_left (by simpa using h1)] at this
      exact this
  · apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp only [List.getElem_map]
      obtain ⟨hnd, hge⟩ := cupSrcLetters_spec (Cat := Cat) (ws := ws) W (Cat.cupChainR ws x ss) s
      have hmem : (Cat.cupLetters ws W (Cat.cupChainR ws x ss) s)[k]'(by simpa using h1) ∈
          Cat.cupLetters ws W (Cat.cupChainR ws x ss) s := List.getElem_mem _
      set c := (Cat.cupLetters ws W (Cat.cupChainR ws x ss) s)[k]'(by simpa using h1)
      have hc1 : c.1.1 = n + leafCount (Cat.idPorts ws s.1) := by
        unfold cupLetters lettersAt at hmem
        simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨i, -, e⟩ | ⟨i, -, e⟩ <;> rw [← e]
      have hn1 : ¬ c.1.1 < n := by omega
      have hn2 : c.1 ∉ Cat.cupSrcLetters ws W (Cat.cupChainR ws x ss) s := by
        intro hin
        unfold cupSrcLetters at hin
        rw [hsrc, List.map_append] at hin
        obtain ⟨a2⟩ := idPorts_letters (Cat := Cat) (ws := ws) W s.1 n
        rcases List.mem_append.mp hin with hin | hin
        · have := ((idPorts_letters (Cat := Cat) (ws := ws) W s.1 n).2 _ hin).2; omega
        · have := ((idPorts_letters (Cat := Cat) (ws := ws) W s.2.2 _).2 _ hin).1; omega
      simp only [traceR, if_neg hn2]
      rw [if_neg hn1]
  · apply List.ext_getElem
    · simp only [List.length_map, List.length_drop]; omega
    · intro k h1 h2
      simp only [List.getElem_map, List.getElem_drop]
      have hk : IA.length + k < (IA ++ IB).length := by simp only [List.length_map] at h1; simp; omega
      have := hstep (IA.length + k) hk
      rw [List.getElem_append_right (by omega)] at this
      simpa using this

end PlusCatalogue

end SymPlGH.Paper.Section14Record
