module

public import SymPlGH.Even.Direct.Cut.CutGraphSim

/-!
# The cap of a ribbon keeps the reading of a node

Lemmas 14.23 and 14.34 (at the cap of a ribbon the entering run of every
pair takes the member of the other; an entering end reads the frame of its run and the leaving end reads the group
term computed by that node).

At the cap of the first two ports of a node, read at the frames pulled back through the substitutions of the cap, the
node after the cap reads the same values at the frames themselves (`simAt_capNodeW`): the remaining runs, the oracle
values and the carried positions are evaluated at the pulled back frames; the cap of the ribbon reads the exposed ends
of its two ports under their prefixes; a read entry of the cap carries the member of the read letter times the member
of the leaving run relative to that of the entering one; and since the paired runs agree after the substitutions, the
two ends of every unread letter of the ribbon carry one member under the prefixes of the cap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## Lists -/

section Lists

/-- Lists related pointwise along a list of indices, filtered alike. -/
theorem forall₂_filterMap {α β γ : Type} {Rel : β → γ → Prop} (f : α → Option β) (g : α → Option γ) :
    ∀ l : List α, (∀ a ∈ l, Option.Rel Rel (f a) (g a)) → List.Forall₂ Rel (l.filterMap f) (l.filterMap g)
  | [], _ => .nil
  | a :: l, h => by
      have ih := forall₂_filterMap f g l fun b hb => h b (List.mem_cons_of_mem _ hb)
      have ha := h a List.mem_cons_self
      rw [List.filterMap_cons, List.filterMap_cons]
      cases hfa : f a with
      | none =>
          cases hga : g a with
          | none => exact ih
          | some c => rw [hfa, hga] at ha; cases ha
      | some b =>
          cases hga : g a with
          | none => rw [hfa, hga] at ha; cases ha
          | some c =>
              rw [hfa, hga] at ha
              cases ha with
              | some hbc => exact .cons hbc ih

/-- The first members of two related lists under predicates agreeing on related members are related. -/
theorem find?_rel {α β : Type} {Rel : α → β → Prop} (P : α → Bool) (Q : β → Bool) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ → (∀ a b, Rel a b → P a = Q b) →
      Option.Rel Rel (l₁.find? P) (l₂.find? Q)
  | [], [], .nil, _ => .none
  | a :: _, b :: _, .cons hab t, h => by
      rw [List.find?_cons, List.find?_cons, h a b hab]
      cases Q b
      · exact find?_rel P Q t h
      · exact .some hab

/-- Mapping related options along related functions gives related options. -/
theorem Option.rel_map {α β γ δ : Type} {Rel : α → β → Prop} {Rel' : γ → δ → Prop} (f : α → γ) (g : β → δ)
    (hfg : ∀ a b, Rel a b → Rel' (f a) (g b)) : ∀ {x : Option α} {y : Option β}, Option.Rel Rel x y →
      Option.Rel Rel' (x.map f) (y.map g)
  | _, _, .some h => .some (hfg _ _ h)
  | _, _, .none => .none

/-- Mapping a mapped list of lists at an index is mapping the entry. -/
theorem getD_map_map {α β : Type} (g : α → β) (l : List (List α)) (m : ℕ) :
    (l.map (List.map g)).getD m [] = (l.getD m []).map g := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[m]? <;> rfl

/-- Mapping a list at an index in range is mapping the entry. -/
theorem getD_map_of_lt {α β : Type} (g : α → β) {l : List α} {j : ℕ} (hj : j < l.length) (d : α) (d' : β) :
    (l.map g).getD j d' = g (l.getD j d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
  rfl

/-- The entry of a reversed list at an index in range is the mirrored entry. -/
theorem getD_reverse_of_lt {α : Type} {l : List α} {i : ℕ} (hi : i < l.length) (d : α) :
    l.reverse.getD i d = l.getD (l.length - 1 - i) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse hi, List.getD_eq_getElem?_getD]

end Lists

/-! ## Substitutions and runs -/

/-- **A substitution of the frames of a cap keeps a run without a frame at its end without one.** -/
alias frameOf_capSubst_none := SymPlGH.Record.Direct.frameOf_capSubst_none

/-- Substituting caps into a term without a frame leaves it without a frame. -/
theorem frameOf_capSubst_none' (ps : List (AccTerm × AccTerm)) {a : AccTerm} (h : frameOf a = none) :
    frameOf (capSubst ps a) = none :=
  frameOf_capSubst_none ps.length ps le_rfl a h

/-- Capping a node adds one word plus the row length plus one. -/
theorem wordCount_capNode {L : ExactFieldPresentation} {R : RecordDatum L} (e0 : ℕ) (addr : ℕ → ℕ) (p' : ℕ × Bool)
    (row : List (ℕ × Bool)) (c : CExpr R.signature) :
    wordCount (capNode e0 addr p' row c) = wordCount c + (1 + (row.length + 1)) := by
  simp only [capNode, wordCount, wordCount_idRow]

section Runs

variable (Dd : ReplayDeco) (p : MacroState)

/-- **The first position of a run is its index**, with runs of one letter. -/
theorem runStart_of_unit {q : ℕ × Bool} (hunit : ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1) {j : ℕ}
    (hj : j ≤ (Dd.portSegs p q).length) : runStart Dd p q j = j := by
  unfold runStart
  have hmap : (Dd.portSegs p q).map (fun s => (Dd.prog p).len s.1) =
      List.replicate (Dd.portSegs p q).length 1 := by
    rw [List.eq_replicate_iff]
    exact ⟨by simp, fun b hb => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
      exact hunit s hs⟩
  rw [hmap, List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one, Nat.min_eq_left hj]

/-- **The member of a run** of one letter is read at the exposed end of its position. -/
theorem runMember_eq {q : ℕ × Bool} {vk : ℕ × ℕ} (hq : portVertex p q = some vk) {j : ℕ}
    (hj : runStart Dd p q j = j) (P : AccTerm) : runMember Dd p q j P = .at (portEnd p q j) P := by
  simp only [runMember, portEnd, hq, hj]

end Runs

/-! ## The cap -/

section Cap

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G)

/-- **The cap of the first two ports of a node keeps its reading** (Lemma 14.34): read at the frames pulled
back through the substitutions of the cap, the node reads the same values after the cap at the frames themselves; the
cap of the ribbon reads the exposed ends of its two ports under their prefixes, the read entries of the cap carry
their members, and the two ends of every unread letter of the ribbon carry one member under the prefixes of the cap. -/
theorem simAt_capNodeW (e0 : ℕ) (addr : ℕ → ℕ) (hPL : PortLetters Dd p v) {q0 p' : ℕ × Bool}
    (hq0e : q0 = (p'.1, !p'.2)) {vk0 vk1 : ℕ × ℕ} (hq0 : portVertex p q0 = some vk0)
    (hq1 : portVertex p p' = some vk1) (hu0 : ∀ s ∈ Dd.portSegs p q0, (Dd.prog p).len s.1 = 1)
    (hu1 : ∀ s ∈ Dd.portSegs p p', (Dd.prog p).len s.1 = 1)
    (hsym : ∀ i < portLen p p', readAt NT Dd p p' (portLen p p' - 1 - i) = readAt NT Dd p q0 i)
    (hent : ∀ i < portLen p p', (Dd.entOf p p').getD (portLen p p' - 1 - i) false = !(Dd.entOf p q0).getD i false)
    {row : List (ℕ × Bool)} {xW xI : NodeW R} {xK : NodeKt R} {o : ℕ} {Z : ℕ → G}
    (hag : CapAgreeRG (Dd.entOf p) (Dd.resetFlags NT p) G p' xW)
    (h : SimAt X NT Dd hpos transportLabel coreOf rail p leaf v (q0 :: p' :: row) xW xI xK o
      (capPb (lo leaf o) (capPairs (Dd.entOf p) p' xW) Z)) :
    SimAt X NT Dd hpos transportLabel coreOf rail p leaf v row
      (capNodeW (Dd.segsOf p) e0 addr (Dd.entOf p) p' row xW) (capNodeW (Dd.segsOf p) e0 addr (Dd.entOf p) p' row xI)
      (capNodeKt NT Dd p e0 addr p' row xK) o Z := by
  subst hq0e
  obtain ⟨cW, ⟨mssW, tW, crW⟩⟩ := xW
  obtain ⟨cI, ⟨mssI, tI, crI⟩⟩ := xI
  obtain ⟨cK, ⟨PsK, tK, crK, offK⟩⟩ := xK
  obtain ⟨hexpr, hexprI, hportsI, hcarI, hlenW, hlenK, hpf, hruns, hports, hreads, hkI, hkK, hturns, hinp, hcar,
    hribs⟩ := h
  dsimp only at hexpr hexprI hportsI hcarI hlenW hlenK hpf hruns hports hreads hkI hkK hturns hinp hcar hribs
  subst cK cI mssI crI
  obtain ⟨ms0, ms1, rest, rfl⟩ : ∃ ms0 ms1 rest, mssW = ms0 :: ms1 :: rest := by
    rcases mssW with _ | ⟨ms0, _ | ⟨ms1, rest⟩⟩
    · simp at hlenW
    · simp at hlenW
    · exact ⟨ms0, ms1, rest, rfl⟩
  obtain ⟨P0, P1, Ps, rfl⟩ : ∃ P0 P1 Ps, PsK = P0 :: P1 :: Ps := by
    rcases PsK with _ | ⟨P0, _ | ⟨P1, Ps⟩⟩
    · simp at hlenK
    · simp at hlenK
    · exact ⟨P0, P1, Ps, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlenW hlenK
  -- the lengths of the two ports of the cap
  obtain ⟨hs0, -⟩ := hPL _ vk0 hq0
  obtain ⟨hs1, -⟩ := hPL _ vk1 hq1
  have hl0 : ms0.length = portLen p p' := by
    have := hruns 0 (by simp)
    simp only [List.getD_cons_zero] at this
    exact this
  have hl1 : ms1.length = portLen p p' := by
    have := hruns 1 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at this
    exact this
  have hs0' : (Dd.portSegs p (p'.1, !p'.2)).length = portLen p p' := hs0
  have hs1' : (Dd.portSegs p p').length = portLen p p' := hs1
  have hP0 : AccTerm.frames P0 = [] := hpf P0 (by simp)
  have hP1 : AccTerm.frames P1 = [] := hpf P1 (by simp)
  have hPs : ∀ m, AccTerm.frames (Ps.getD m .one) = [] := by
    intro m
    rw [List.getD_eq_getElem?_getD]
    cases hm : Ps[m]? with
    | none => rfl
    | some P => exact hpf P (by simp [List.mem_of_getElem? hm])
  -- the agreement of the paired runs and the read runs of the cap
  have hreadW : ∀ i < portLen p p', readAt NT Dd p (p'.1, !p'.2) i = (Dd.resetFlags NT p (p'.1, !p'.2)).getD i false :=
    fun i hi => readAt_of_unit NT Dd p hu0 (by rw [hs0']; exact hi)
  have hreadP : ∀ i < portLen p p', readAt NT Dd p p' i = (Dd.resetFlags NT p p').getD i false :=
    fun i hi => readAt_of_unit NT Dd p hu1 (by rw [hs1']; exact hi)
  obtain ⟨-, hagi⟩ := hag
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero] at hagi
  have hagree : ∀ i < portLen p p', readAt NT Dd p (p'.1, !p'.2) i = false →
      (ms0.getD i .one).eval (lo leaf o)
          (capPb (lo leaf o) (capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW)) Z) =
        (ms1.getD (portLen p p' - 1 - i) .one).eval (lo leaf o)
          (capPb (lo leaf o) (capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW)) Z) := by
    intro i hi hr
    rcases (hagi i (by rw [hl0]; exact hi)).1 with hA | hA
    · have := hA (lo leaf o) Z
      simp only [capF, eval_capSubst'] at this
      rw [this, getD_reverse_of_lt (by rw [hl1]; exact hi), hl1]
    · exfalso
      cases he : (Dd.entOf p (p'.1, !p'.2)).getD i false
      · simp only [he, Bool.false_eq_true, ↓reduceIte, hl1] at hA
        rw [← hreadP _ (by omega), hsym i hi, hr] at hA
        exact Bool.false_ne_true hA
      · simp only [he, ↓reduceIte] at hA
        rw [← hreadW i hi, hr] at hA
        exact Bool.false_ne_true hA
  have hframe : ∀ i < portLen p p',
      (frameOf (if (Dd.entOf p (p'.1, !p'.2)).getD i false then ms0.getD i .one
        else ms1.reverse.getD i .one)).isNone =
      (if (Dd.entOf p (p'.1, !p'.2)).getD i false then (Dd.resetFlags NT p (p'.1, !p'.2)).getD i false
        else (Dd.resetFlags NT p p').getD ((Dd.portSegs p p').length - 1 - i) false) := by
    intro i hi
    have hb := (hagi i (by rw [hl0]; exact hi)).2
    rw [hl1] at hb
    rw [hs1']
    cases he : (Dd.entOf p (p'.1, !p'.2)).getD i false
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      rw [getD_reverse_of_lt (by rw [hl1]; exact hi), hl1] at hb ⊢
      cases hf : (frameOf (ms1.getD (portLen p p' - 1 - i) .one)).isNone
      · cases hrd : (Dd.resetFlags NT p p').getD (portLen p p' - 1 - i) false
        · rfl
        · exfalso
          have hen : (Dd.entOf p p').getD (portLen p p' - 1 - i) false = true := by rw [hent i hi, he]; rfl
          have := hreads 1 (by simp) (portLen p p' - 1 - i) (by simp [hl1]; omega) (by simpa using hen)
            (by simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [hreadP _ (by omega)]; exact hrd)
          simp only [List.getD_cons_succ, List.getD_cons_zero] at this
          rw [this] at hf
          exact Bool.false_ne_true hf.symm
      · exact (hb (Option.isNone_iff_eq_none.mp hf)).symm
    · simp only [he, ↓reduceIte] at hb ⊢
      cases hf : (frameOf (ms0.getD i .one)).isNone
      · cases hrd : (Dd.resetFlags NT p (p'.1, !p'.2)).getD i false
        · rfl
        · exfalso
          have := hreads 0 (by simp) i (by simp [hl0]; exact hi) (by simpa using he)
            (by simp only [List.getD_cons_zero]; rw [hreadW i hi]; exact hrd)
          simp only [List.getD_cons_zero] at this
          rw [this] at hf
          exact Bool.false_ne_true hf.symm
      · exact (hb (Option.isNone_iff_eq_none.mp hf)).symm
  -- the explicit node after the cap
  have eW : capNodeW (Dd.segsOf p) e0 addr (Dd.entOf p) p' row (cW, ms0 :: ms1 :: rest, tW, crW) =
      (capNode e0 addr p' row cW, rest.map (List.map (capSubst (capPairs (Dd.entOf p) p'
          (cW, ms0 :: ms1 :: rest, tW, crW)))),
        tW.map (fun t => (t.1, t.2.map (capSubst (capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW))))) ++
          [(wordCount cW, (DecoSel.cat (runSel (Dd.segsOf p) (p'.1, !p'.2) ms0) (runSel (Dd.segsOf p) p' ms1)).map
            (capSubst (capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW))))],
        (crW ++ readEntries (Dd.segsOf p) (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW)).map
          (fun e => (capSubst (capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW)) e.1, e.2))) := rfl
  have eI : capNodeW (Dd.segsOf p) e0 addr (Dd.entOf p) p' row (cW, ms0 :: ms1 :: rest, tI, crW) =
      (capNode e0 addr p' row cW, rest.map (List.map (capSubst (capPairs (Dd.entOf p) p'
          (cW, ms0 :: ms1 :: rest, tW, crW)))),
        tI.map (fun t => (t.1, t.2.map (capSubst (capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW))))) ++
          [(wordCount cW, (DecoSel.cat (runSel (Dd.segsOf p) (p'.1, !p'.2) ms0) (runSel (Dd.segsOf p) p' ms1)).map
            (capSubst (capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW))))],
        (crW ++ readEntries (Dd.segsOf p) (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW)).map
          (fun e => (capSubst (capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW)) e.1, e.2))) := rfl
  have eK : capNodeKt NT Dd p e0 addr p' row (cW, P0 :: P1 :: Ps, tK, crK, offK) =
      (capNode e0 addr p' row cW, Ps, tK ++ [(wordCount cW, .ribCap (p'.1, !p'.2) P0 p' P1)],
        crK ++ (List.range (Dd.portSegs p (p'.1, !p'.2)).length).filterMap
          (readEntryKt NT Dd p p' (cW, P0 :: P1 :: Ps, tK, crK, offK)), offK) := rfl
  have eRE : readEntries (Dd.segsOf p) (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW) =
      (List.range (portLen p p')).filterMap
        (readEntry (Dd.segsOf p) (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW)) := by
    simp only [readEntries, List.headD_cons, hl0]
  rw [eW, eI, eK, eRE, hs0']
  have hev : ∀ c : AccTerm,
      (capSubst (capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW)) c).eval (lo leaf o) Z =
        c.eval (lo leaf o) (capPb (lo leaf o) (capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW)) Z) :=
    fun c => eval_capSubst' (lo leaf o) _ c Z
  -- the substituted terms read at the frames are the terms read at the pulled back frames
  obtain ⟨ps, hps⟩ : ∃ ps, capPairs (Dd.entOf p) p' (cW, ms0 :: ms1 :: rest, tW, crW) = ps := ⟨_, rfl⟩
  rw [hps] at hev hports hturns hinp hcar hagree ⊢
  obtain ⟨Z0, hZ0⟩ : ∃ Z0, capPb (lo leaf o) ps Z = Z0 := ⟨_, rfl⟩
  rw [hZ0] at hev hports hturns hinp hcar hagree
  have hmapev : ∀ σ : DecoSel R AccTerm,
      (σ.map (capSubst ps)).map (AccTerm.eval (lo leaf o) Z) = σ.map (AccTerm.eval (lo leaf o) Z0) := by
    intro σ
    rw [decoSel_map_map]
    congr 1
    funext c
    exact hev c
  have hZ : ∀ {P : AccTerm}, AccTerm.frames P = [] → P.eval (lo leaf o) Z0 = P.eval (lo leaf o) Z := by
    intro P hP
    exact AccTerm.eval_congr_frames _ P fun j hj => by simp [hP] at hj
  have hm0 : ∀ j < ms0.length, (ms0.getD j .one).eval (lo leaf o) Z0 =
      (AccTerm.shift o P0).eval leaf (fun _ => 1) * (v (portEnd p (p'.1, !p'.2) j)).2.2 := by
    intro j hj
    have := hports 0 (by simp) j (by simpa using hj)
    simp only [List.getD_cons_zero] at this
    rw [this, ← eval_lo_of_frames leaf o hP0 Z0]
  have hm1 : ∀ j < ms1.length, (ms1.getD j .one).eval (lo leaf o) Z0 =
      (AccTerm.shift o P1).eval leaf (fun _ => 1) * (v (portEnd p p' j)).2.2 := by
    intro j hj
    have := hports 1 (by simp) j (by simpa using hj)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at this
    rw [this, ← eval_lo_of_frames leaf o hP1 Z0]
  have hwc : wordCount (capNode e0 addr p' row cW) = wordCount cW + (1 + (row.length + 1)) :=
    wordCount_capNode e0 addr p' row cW
  refine
    { expr := rfl
      exprI := rfl
      portsI := rfl
      carriedI := rfl
      lenW := by simp [hlenW]
      lenK := hlenK
      pfree := fun P hP => hpf P (by simp [hP])
      runs := by
        intro m hm
        rw [getD_map_map, List.length_map]
        simpa using hruns (m + 2) (by simp; omega)
      ports := by
        intro m hm j hj
        rw [getD_map_map, List.length_map] at hj
        rw [getD_map_map, getD_map_of_lt _ hj .one, hev, ← hZ (hPs m)]
        simpa using hports (m + 2) (by simp; omega) j (by simpa using hj)
      reads := by
        intro m hm j hj he hr
        rw [getD_map_map, List.length_map] at hj
        rw [getD_map_map, getD_map_of_lt _ hj .one]
        have h2 := hreads (m + 2) (by simp; omega) j (by simpa using hj) (by simpa using he) (by simpa using hr)
        exact frameOf_capSubst_none' ps (by simpa using h2)
      keysI := by
        intro t ht
        rw [hwc]
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at ht
        rcases ht with ⟨t', ht', rfl⟩ | rfl
        · have := hkI t' ht'; simp only; omega
        · simp only; omega
      keysK := by
        intro t ht
        rw [hwc]
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · have := hkK t ht; omega
        · simp only; omega
      turns := by
        refine List.rel_append ?_ (List.Forall₂.cons ⟨rfl, fun dv => ?_⟩ List.Forall₂.nil)
        · rw [List.forall₂_map_left_iff]
          refine hturns.imp fun a b hab => ⟨hab.1, fun dv => ?_⟩
          rw [hmapev]
          exact hab.2 dv
        · rw [hmapev, slots_map_cat, slots_runSel_portItems dv leaf v hPL hq0 _ ms0 _ (by rw [hl0]; rfl) hm0,
            slots_runSel_portItems dv leaf v hPL hq1 _ ms1 _ hl1 hm1]
          simp only [KeyOrigin.shift, originRead, List.flatMap_append]
      inputs := by
        intro tI' htI tK' htK hkey u k horig hin dv
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at htI
        simp only [List.mem_append, List.mem_singleton] at htK
        rcases htK with htK | rfl
        · rcases htI with ⟨t0, ht0, rfl⟩ | rfl
          · rw [hmapev]
            exact hinp t0 ht0 tK' htK hkey u k horig hin dv
          · have := hkK tK' htK
            simp only at hkey
            omega
        · simp at horig
      carried := by
        rw [List.map_append]
        refine List.rel_append ?_ ?_
        · rw [List.forall₂_map_left_iff]
          refine hcar.imp fun a b hab => ⟨hab.1, ?_⟩
          rw [hev]
          exact hab.2
        · rw [List.map_filterMap]
          refine forall₂_filterMap _ _ _ fun i hi => ?_
          have hi' : i < portLen p p' := List.mem_range.mp hi
          have hjP : portLen p p' - 1 - i < portLen p p' := by omega
          have hrs0 : runStart Dd p (p'.1, !p'.2) i = i := runStart_of_unit Dd p hu0 (by rw [hs0']; omega)
          have hrs1 : runStart Dd p p' (portLen p p' - 1 - i) = portLen p p' - 1 - i :=
            runStart_of_unit Dd p hu1 (by rw [hs1']; omega)
          have hmF := runMember_eq Dd p hq0 hrs0 P0
          have hmP := runMember_eq Dd p hq1 hrs1 P1
          have hcond := hframe i hi'
          rw [hs1'] at hcond
          have hrev : ms1.reverse.getD i .one = ms1.getD (portLen p p' - 1 - i) .one := by
            rw [getD_reverse_of_lt (by rw [hl1]; exact hi'), hl1]
          rw [hrev] at hcond
          unfold readEntry readEntryKt capEnters
          simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, hl1, hs1', hrev]
          rw [hmF, hmP]
          cases he : (Dd.entOf p (p'.1, !p'.2)).getD i false
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
            rw [hcond]
            cases hrd : (Dd.resetFlags NT p p').getD (portLen p p' - 1 - i) false
            · exact .none
            · simp only [↓reduceIte, Option.map_map]
              refine Option.rel_map _ _ ?_ (find?_rel _ _ hcar fun a b hab => by rw [hab.1])
              intro a b hab
              refine ⟨by simp [hab.1], ?_⟩
              simp only [Function.comp_apply, MemberRead.shift, memberEval, hev, AccTerm.eval, hab.2]
              rw [hm1 _ (by rw [hl1]; exact hjP), hm0 _ (by rw [hl0]; exact hi')]
          · simp only [he, ↓reduceIte] at hcond ⊢
            rw [hcond]
            cases hrd : (Dd.resetFlags NT p (p'.1, !p'.2)).getD i false
            · exact .none
            · simp only [↓reduceIte, Option.map_map]
              refine Option.rel_map _ _ ?_ (find?_rel _ _ hcar fun a b hab => by rw [hab.1])
              intro a b hab
              refine ⟨by simp [hab.1], ?_⟩
              simp only [Function.comp_apply, MemberRead.shift, memberEval, hev, AccTerm.eval, hab.2]
              rw [hm0 _ (by rw [hl0]; exact hi'), hm1 _ (by rw [hl1]; exact hjP)]
      ribs := by
        intro t ht q0 P0' q1 P1' heq
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact hribs t ht q0 P0' q1 P1' heq
        · simp only [KeyOrigin.ribCap.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
          intro i hi hr
          have hi' : i < portLen p p' := hi
          have := hagree i hi' hr
          rw [hm0 _ (by rw [hl0]; exact hi'), hm1 _ (by rw [hl1]; omega)] at this
          exact this }

end Cap

end CutGraph

end SymPlGH.Record.Direct
