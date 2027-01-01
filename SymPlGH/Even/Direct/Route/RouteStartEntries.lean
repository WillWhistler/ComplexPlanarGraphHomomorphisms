module

public import SymPlGH.Even.Direct.Lifted.LiftedRouteCompatEntries
public import SymPlGH.Even.Direct.Route.RouteOwnerStartOne
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.Route.Notation
public import SymPlGH.Even.Direct.Lifted.Notation

/-!
# The typing starts of the route's typed datum read the starts of their labels

Lemmas 14.34 and 14.37 (one start of a strand is chosen and every further start equals its transported slot), read at
the typed datum (Lemma 14.24).

A typing start of a node is a carried variable whose entry has the unit as member and a decorated letter without
decoration labelled by the start (`startsTD_of_witness`). The members of the runs of a node are those of its segments
where they leave, the unit at the reset runs and frames elsewhere (`getElem?_enterFrames`, `zip_enterFrames_leave`).
A coupon node starts the strands of its leaving letters at its reader layer, under the unit (`couponMarks_witness`). A
read of a label that no node starts reads the representative start of its strand at a reset run, entering at its port
(`decoRd_readAt`), so its member is the unit there and its letter carries the label of the read
(`decoReads_witness`). So the start condition of the typed datum holds at every typing start of a coupon node of the
route (`routeCoupon_starts`) and of an owner (`routeOwner_starts`), whose own starts carry the unit
(`routeOwner_startOne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

without_info_trees
local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The members of the runs -/

section Members

variable (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool)

/-- **The members of the runs of a port**: those of its leaving segments, the unit at its read runs, frames
elsewhere. -/
theorem getElem?_enterFrames : ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) (k : ℕ)
    (q : ℕ × Bool) (ms : List AccTerm), row[k]? = some q → mss[k]? = some ms →
    ∃ b, (enterFrames segsQ rd base row mss)[k]? = some (((segsQ q).zip ms).mapIdx fun i sm =>
      if sm.1.2.2.1 then sm.2 else if (rd q).getD i false then AccTerm.one else .frame (b + i))
  | _, [], _, _, _, _, h, _ => by simp at h
  | _, _ :: _, [], _, _, _, _, h => by simp at h
  | base, q' :: row, ms' :: mss, 0, q, ms, h1, h2 => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2
      exact ⟨base, by simp [enterFrames]⟩
  | base, q' :: row, ms' :: mss, k + 1, q, ms, h1, h2 => by
      simp only [List.getElem?_cons_succ] at h1 h2
      obtain ⟨b, hb⟩ := getElem?_enterFrames _ row mss k q ms h1 h2
      exact ⟨b, by simpa [enterFrames] using hb⟩

/-- **A reset run of a port enters under the unit**: an entering read run of a port has the unit as member. -/
theorem enterFrames_read_one (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) (k : ℕ)
    (q : ℕ × Bool) (ms : List AccTerm) (h1 : row[k]? = some q) (h2 : mss[k]? = some ms)
    (hl : ms.length = (segsQ q).length) (i : ℕ) (hi : i < (segsQ q).length)
    (hent : ((segsQ q)[i]'hi).2.2.1 = false) (hr : (rd q).getD i false = true) :
    ∃ E, (enterFrames segsQ rd base row mss)[k]? = some E ∧ E.length = (segsQ q).length ∧
      E.getD i .one = .one := by
  obtain ⟨b, hb⟩ := getElem?_enterFrames segsQ rd base row mss k q ms h1 h2
  refine ⟨_, hb, by simp [hl], ?_⟩
  have hiz : i < ((segsQ q).zip ms).length := by simp [hl, hi]
  rw [List.getD_eq_getElem _ _ (by simpa using hiz), List.getElem_mapIdx]
  rw [List.getD_eq_getElem?_getD] at hr
  simp [List.getElem_zip, hent, hr]

end Members

/-! ## The read layers -/

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram)
  (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ws : WordProgram) (letter : ℕ × Bool → Fin R.letters)
  (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm))

/-- **A read layer carries its read at the base**, at the first place of its port in the row. -/
theorem layerCarried_witness (q0 : ℕ × Bool) (n : ℕ) : ∀ (base : ℕ) (row : List (ℕ × Bool))
    (mss : List (List AccTerm)), q0 ∈ row → mss.length = row.length →
    ∃ (k : ℕ) (ms : List AccTerm), row[k]? = some q0 ∧ mss[k]? = some ms ∧
      ((readRef P (segsQ q0) ms n).1, (readRef P (segsQ q0) ms n).2, base) ∈ layerCarried P segsQ q0 n base row mss
  | _, [], _, h, _ => absurd h List.not_mem_nil
  | _, _ :: _, [], _, hl => by simp at hl
  | base, q :: row, ms :: mss, h, hl => by
      by_cases hq : q = q0
      · subst hq
        exact ⟨0, ms, rfl, rfl, by simp [layerCarried]⟩
      · have hm : q0 ∈ row := (List.mem_cons.mp h).resolve_left (Ne.symm hq)
        obtain ⟨k, ms', h1, h2, h3⟩ := layerCarried_witness q0 n base row mss hm (by simpa using hl)
        refine ⟨k + 1, ms', h1, h2, ?_⟩
        simp only [layerCarried, hq, ↓reduceIte, List.nil_append, Nat.add_zero]
        exact h3

/-- **The reads of a row carry each read at its variable**: the `i`-th strand start read at a port of the row is
carried at the variable `nVars c + i`, at the decorated letter read at its place in the word of its port, under the
members of that port. -/
theorem readsCarried_witness (hnd : row.Nodup) (hl : mss.length = row.length) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature) (i : ℕ)
      (hi : i < (pieces.filter fun st => decide (readPort endOf st ∈ row)).length),
      ∃ (k : ℕ) (ms : List AccTerm),
        row[k]? = some (readPort endOf (pieces.filter fun st => decide (readPort endOf st ∈ row))[i]) ∧
        mss[k]? = some ms ∧
        ((readRef P (segsQ (readPort endOf (pieces.filter fun st => decide (readPort endOf st ∈ row))[i])) ms
            (portWordAt ws (readPorts (pieces.filter fun st => decide (readPort endOf st ∈ row))[i].2
              (endOf (pieces.filter fun st => decide (readPort endOf st ∈ row))[i].2.2.1)).1).length).1,
          (readRef P (segsQ (readPort endOf (pieces.filter fun st => decide (readPort endOf st ∈ row))[i])) ms
            (portWordAt ws (readPorts (pieces.filter fun st => decide (readPort endOf st ∈ row))[i].2
              (endOf (pieces.filter fun st => decide (readPort endOf st ∈ row))[i].2.2.1)).1).length).2,
          nVars c + i) ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces c
  | [], _, _, hi => by simp at hi
  | st :: rest, c, i, hi => by
      by_cases h : readPort endOf st ∈ row
      · have hF : ((st :: rest).filter fun st => decide (readPort endOf st ∈ row)) =
            st :: rest.filter fun st => decide (readPort endOf st ∈ row) := by
          simp [h]
        have hnv : nVars (CExpr.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) =
            nVars c + 1 := by
          have hc := nVars_readLayer_count (R := R) e0 addr (readPort endOf st)
            (letter (st.2.2.1, endOf st.2.2.1)) (readPorts st.2 (endOf st.2.2.1)) row
          rw [List.count_eq_one_of_mem hnd h] at hc
          simp only [nVars, CExpr.varKinds, List.length_append] at hc ⊢
          rw [show readPieceOf letter endOf st = readPiece (letter (st.2.2.1, endOf st.2.2.1))
            (readPorts st.2 (endOf st.2.2.1)) from rfl, hc]
        simp only [hF] at hi ⊢
        cases i with
        | zero =>
            obtain ⟨k, ms, h1, h2, h3⟩ := layerCarried_witness P segsQ (readPort endOf st)
              (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length (nVars c) row mss h hl
            refine ⟨k, ms, h1, h2, ?_⟩
            simp only [readsCarried, h, ↓reduceIte, List.getElem_cons_zero, Nat.add_zero]
            exact List.mem_append_left _ h3
        | succ j =>
            obtain ⟨k, ms, h1, h2, h3⟩ := readsCarried_witness hnd hl rest
              (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) j
              (by simpa using hi)
            refine ⟨k, ms, by simpa using h1, h2, ?_⟩
            simp only [readsCarried, h, ↓reduceIte, List.getElem_cons_succ]
            rw [hnv, show nVars c + 1 + j = nVars c + (j + 1) by omega] at h3
            exact List.mem_append_right _ h3
      · have hF : ((st :: rest).filter fun st => decide (readPort endOf st ∈ row)) =
            rest.filter fun st => decide (readPort endOf st ∈ row) := by
          simp [h]
        simp only [hF] at hi ⊢
        obtain ⟨k, ms, h1, h2, h3⟩ := readsCarried_witness hnd hl rest c i hi
        refine ⟨k, ms, h1, h2, ?_⟩
        simp only [readsCarried, h, ↓reduceIte]
        exact h3

/-- **The read of a port at a place below its segments of one letter** is the member and the segment of that place. -/
theorem readRef_one (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (hone : ∀ σ ∈ l, P.len σ.1 = 1)
    (hl : ms.length = l.length) (n : ℕ) (hn : n < l.length) :
    readRef P l ms n = (ms.getD n .one, ((l[n]'hn).1, 0, (l[n]'hn).2.1)) := by
  unfold readRef
  rw [letterRefs_one P l ms hone, List.getD_eq_getElem _ _ (by simp [hl, hn])]
  simp [List.getElem_zip, List.getElem?_eq_getElem (show n < ms.length by omega)]

end Reads

/-! ## Starts from their carried entries -/

section Witness

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {act : H → RT.Perms → RT.Perms} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (pv : ℕ → RT.Perms ⋊[actHom hact hmul] H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- **The typing starts of a node read the starts of their labels at the typed datum** (Lemma 14.34): at a program
without decorations, when the carried entries of the node have distinct variables and read letters of the kinds of
their variables, and every start has a carried entry at its variable whose member evaluates to the unit and whose letter
carries its label, every carried entry at a start reads a letter of the kind of its variable labelled by the start,
under a member whose product with the value of its decorations is the unit. -/
theorem startsTD_of_witness (hplain : P.Plain) (c : CExpr R₀.signature) (E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (marks : List ((ℕ × ℕ) × ℕ)) (huniq : ∀ e ∈ E, ∀ e' ∈ E, e'.2.2 = e.2.2 → e' = e)
    (hk : ∀ e ∈ E, ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
      (CExpr.varKinds c)[e.2.2]? = some (some (lo t'.1)))
    (leaf fr : ℕ → RT.Perms ⋊[actHom hact hmul] H)
    (hW : ∀ s ∈ marks, ∃ e ∈ E, e.2.2 = s.2 ∧ e.1.eval leaf fr = 1 ∧ posLabel P e.2.1 = s.1) :
    ∀ s ∈ marks, ∀ e ∈ E, e.2.2 = s.2 →
      ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
        (CExpr.varKinds c)[e.2.2]? = some (some (lo t'.1)) ∧ t'.2.1 = s.1 ∧
          e.1.eval leaf fr * decoPairU hact hmul pv t' = 1 := by
  intro s hs e he hes
  obtain ⟨e₀, he₀, hv₀, h1, hlab⟩ := hW s hs
  have hee : e = e₀ := huniq e₀ he₀ e he (hes.trans hv₀.symm)
  subst hee
  obtain ⟨t', ht', hkd⟩ := hk e he
  have hnil : t'.2.2 = [] :=
    ReplayDeco.decos_nil_decoWordAt hplain _ _ t' (List.mem_of_getElem? ht')
  refine ⟨t', ht', hkd, ?_, ?_⟩
  · rw [← hlab]
    simp [posLabel, List.getD_eq_getElem?_getD, ht']
  · rw [h1]
    simp [decoPairU, hnil]

end Witness

/-! ## The starts of the leaving letters of a coupon node -/

section CouponStarts

variable (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool)

/-- **Every start of a leaving letter of a coupon node has a carried entry under the unit**, on segments of one
letter, the members of the runs the unit with their entering runs replaced by frames: the entry of the reader
layer at its variable, whose letter carries its label. -/
theorem couponMarks_witness (row : List (ℕ × Bool)) (hone : ∀ σ ∈ row.flatMap segsQ, P.len σ.1 = 1) :
    ∀ s ∈ couponMarks P 1 (row.flatMap segsQ), ∃ e ∈ carriedAt P 1 (row.flatMap segsQ)
        (enterFrames segsQ rd 0 row (row.map fun q => List.replicate (segsQ q).length AccTerm.one)).flatten,
      e.2.2 = s.2 ∧ e.1 = .one ∧ posLabel P e.2.1 = s.1 := by
  intro s hs
  have hlen : List.Forall₂ (fun q m => m.length = (segsQ q).length) row
      (row.map fun q => List.replicate (segsQ q).length AccTerm.one) := by
    clear hs hone
    induction row with
    | nil => exact .nil
    | cons q row ih => exact .cons (by simp) ih
  have hlenE : ((enterFrames segsQ rd 0 row
      (row.map fun q => List.replicate (segsQ q).length AccTerm.one)).flatten).length = (row.flatMap segsQ).length := by
    rw [List.length_flatten, List.length_flatMap]
    clear hs hone
    suffices ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
        List.Forall₂ (fun q m => m.length = (segsQ q).length) row mss →
        ((enterFrames segsQ rd base row mss).map List.length).sum = (row.map fun q => (segsQ q).length).sum from
      this 0 row _ hlen
    intro base row mss h
    induction h generalizing base with
    | nil => rfl
    | @cons q ms row mss h _ ih => simp [enterFrames, ih, h]
  rw [couponMarks_one P _ 1 hone] at hs
  obtain ⟨j, hj, hjs⟩ := List.mem_filterMap.mp hs
  have hj' : j < (row.flatMap segsQ).length := List.mem_range.mp hj
  have hg : (row.flatMap segsQ).getD j (0, false, false, 0) = (row.flatMap segsQ)[j] := List.getD_eq_getElem _ _ hj'
  rw [hg] at hjs
  split_ifs at hjs with hlv
  obtain rfl := (Option.some.inj hjs).symm
  set M := (enterFrames segsQ rd 0 row (row.map fun q => List.replicate (segsQ q).length AccTerm.one)).flatten
    with hM
  have hjM : j < M.length := by rw [hlenE]; exact hj'
  refine ⟨(M[j], (((row.flatMap segsQ)[j]).1, 0, ((row.flatMap segsQ)[j]).2.1), 1 + j), ?_, rfl, ?_, rfl⟩
  · rw [carriedAt_one P 1 _ M hone (by omega)]
    refine List.mem_map.mpr ⟨j, List.mem_range.mpr hj', ?_⟩
    simp only [hg, List.getD_eq_getElem _ _ hjM]
  · have hmem : ((row.flatMap segsQ)[j], M[j]) ∈ (row.flatMap segsQ).zip M := by
      have := List.getElem_mem (l := (row.flatMap segsQ).zip M) (n := j) (by rw [List.length_zip]; omega)
      simpa [List.getElem_zip] using this
    refine zip_enterFrames_leave segsQ rd 0 row _ hlen ?_ _ hmem hlv
    intro ms hms m hm
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hms
    exact List.eq_of_mem_replicate hm

end CouponStarts

/-! ## The starts of the reads of a node -/

section ReadStarts

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram)
  (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool) (ws : WordProgram)
  (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **Every kept read start of a node has a carried entry under the unit** (Lemma 14.34): on ports of
distinct places and segments of one letter, the members of the runs given with their entering read runs set to the
unit, when every kept read reads, at its place in the word of its port, an entering read run whose letter carries the
label of the read, the entry of its read layer is at its variable, under the unit, and its letter carries the label
of the start. -/
theorem readsMarks_witness (keep : ℕ × ℕ → Bool) (row : List (ℕ × Bool)) (hnd : row.Nodup)
    (mss₀ : List (List AccTerm)) (hlen : List.Forall₂ (fun q ms => ms.length = (segsQ q).length) row mss₀)
    (hone : ∀ q ∈ row, ∀ σ ∈ segsQ q, P.len σ.1 = 1)
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature)
    (hread : ∀ st ∈ pieces, readPort endOf st ∈ row → keep (pieceLabel P st) = true →
      ∃ hn : (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length < (segsQ (readPort endOf st)).length,
        ((segsQ (readPort endOf st))[(portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length]'hn).2.2.1 = false ∧
        (rd (readPort endOf st)).getD (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length false = true ∧
        posLabel P (((segsQ (readPort endOf st))[(portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length]'hn).1,
          0, ((segsQ (readPort endOf st))[(portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length]'hn).2.1) =
          pieceLabel P st) :
    ∀ s ∈ (readsMarks P endOf row (nVars c) pieces).filter (fun m => keep m.1),
      ∃ e ∈ readsCarried P segsQ ws letter endOf e0 addr row (enterFrames segsQ rd 0 row mss₀) pieces c,
        e.2.2 = s.2 ∧ e.1 = .one ∧ posLabel P e.2.1 = s.1 := by
  intro s hs
  obtain ⟨hs, hk⟩ := List.mem_filter.mp hs
  rw [readsMarks_eq_zipIdx'] at hs
  obtain ⟨si, hsi, rfl⟩ := List.mem_map.mp hs
  have hsi' := List.mem_zipIdx_iff_getElem?.mp hsi
  set F := pieces.filter fun st => decide (readPort endOf st ∈ row) with hF
  have hi : si.2 < F.length := (List.getElem?_eq_some_iff.mp hsi').1
  have hFi : F[si.2] = si.1 := (List.getElem?_eq_some_iff.mp hsi').2
  have hmemF : si.1 ∈ F := hFi ▸ List.getElem_mem hi
  obtain ⟨hst, hrow⟩ := List.mem_filter.mp hmemF
  have hrow' : readPort endOf si.1 ∈ row := of_decide_eq_true hrow
  have hlE : (enterFrames segsQ rd 0 row mss₀).length = row.length :=
    length_enterFrames_eq segsQ rd 0 row mss₀ hlen.length_eq.symm
  obtain ⟨k, ms, h1, h2, h3⟩ := readsCarried_witness P segsQ ws letter endOf e0 addr row
    (enterFrames segsQ rd 0 row mss₀) hnd hlE pieces c si.2 hi
  simp only [← hF, hFi] at h1 h3
  obtain ⟨hn, hent, hrd, hlab⟩ := hread si.1 hst hrow' (by simpa using hk)
  have hk' : k < row.length := (List.getElem?_eq_some_iff.mp h1).1
  obtain ⟨ms₀, h0⟩ : ∃ ms₀, mss₀[k]? = some ms₀ :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen.length_eq]; exact hk')⟩
  have hl0 : ms₀.length = (segsQ (readPort endOf si.1)).length := by
    have := (List.forall₂_iff_get.mp hlen).2 k hk' (by rw [← hlen.length_eq]; exact hk')
    obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.mp h1
    obtain ⟨_, e2⟩ := List.getElem?_eq_some_iff.mp h0
    simp only [List.get_eq_getElem] at this
    rw [e1, e2] at this
    exact this
  obtain ⟨E, hE, hEl, hE1⟩ := enterFrames_read_one segsQ rd 0 row mss₀ k _ ms₀ h1 h0 hl0 _ hn hent hrd
  rw [h2] at hE
  obtain rfl := Option.some.inj hE
  have hro := readRef_one P (segsQ (readPort endOf si.1)) ms (hone _ hrow') hEl _ hn
  rw [hro] at h3
  refine ⟨_, h3, rfl, hE1, ?_⟩
  exact hlab

end ReadStarts

/-! ## The reads of the labels no node starts -/

section ResetReads

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)

/-- **A read of a label no node starts reads a reset run** (Lemma 14.34): at a decorated replay whose
program extends the ribbon program, addressed by the wrapper, with its entering read runs read and its read letters
entering at their ports, at a node of one-letter port segments, as many as the letters of the words of their ribbons,
a strand start read at a port of the node whose label no node starts reads, at its place in the word of the port, an
entering reset run whose letter carries the label of the start. -/
theorem decoRd_readAt (hprog : ∀ p, ∃ more, Dd.progOf p = ribbonProgram p ++ more)
    (haddr : Dd.addrOf = wrapperAddr) (p : MacroState) (hruns : Dd.DecoReadRuns p) (hend : Dd.DecoReadEnd p)
    (starts : ∀ s ∈ labelStarts p, Dd.addrOf p s.1 < (Dd.progOf p).length)
    (inWord : ∀ s ∈ labelStarts p, s.2 < ((eraseDecorated (Dd.progOf p)).word (Dd.addrOf p s.1)).length)
    (v : MacroVertex) (hv : v ∈ p.1.2.2)
    (hone : ∀ q ∈ v.2, ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1)
    (hW : ∀ q ∈ v.2, ((Dd.words p).word (Dd.addrOf p q.1)).length = (Dd.segsAt p (Dd.addrOf p q.1)).length)
    (st : StrandStart × (ℕ × ℕ × ℕ)) (hst : st ∈ startPieces Dd.progOf Dd.addrOf p)
    (hq : readPort (readEnd (Dd.prog p)) st ∈ v.2) (hfresh : ¬ Dd.NodeStarted NT p (pieceLabel (Dd.prog p) st)) :
    ∃ hn : (portWordAt (Dd.words p) (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length <
        (Dd.portSegs p (readPort (readEnd (Dd.prog p)) st)).length,
      ((Dd.portSegs p (readPort (readEnd (Dd.prog p)) st))[(portWordAt (Dd.words p)
          (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length]'hn).2.2.1 = false ∧
      (decoRd NT Dd p (readPort (readEnd (Dd.prog p)) st)).getD
          (portWordAt (Dd.words p) (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length false = true ∧
      posLabel (Dd.prog p) (((Dd.portSegs p (readPort (readEnd (Dd.prog p)) st))[(portWordAt (Dd.words p)
          (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length]'hn).1, 0,
        ((Dd.portSegs p (readPort (readEnd (Dd.prog p)) st))[(portWordAt (Dd.words p)
          (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length]'hn).2.1) = pieceLabel (Dd.prog p) st := by
  set q := readPort (readEnd (Dd.prog p)) st with hqdef
  set n := (portWordAt (Dd.words p) (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length with hndef
  have hs : st.1 ∈ labelStarts p := (List.of_mem_zip hst).1
  have hq1 : q.1 = st.1.1 := rfl
  have hq2 : q.2 = readEnd (Dd.prog p) st.2.2.1 := rfl
  have hlt : st.1.2 < ((Dd.words p).word (Dd.addrOf p st.1.1)).length := by
    rw [compressWords_word Dd.progOf Dd.addrOf p starts (starts st.1 hs)]
    exact inWord st.1 hs
  have hWq := hW q hq
  rw [hq1] at hWq
  have hlenq : (Dd.portSegs p q).length = (Dd.segsAt p (Dd.addrOf p st.1.1)).length := Dd.length_portSegs p q
  -- the place of the read in the word of its port
  have hplace : (if q.2 then (Dd.segsAt p (Dd.addrOf p q.1)).length - 1 - n else n) = st.1.2 ∧
      n < (Dd.portSegs p q).length := by
    have hpre := startPieces_prefix Dd.progOf Dd.addrOf p starts inWord st hst
    have hsuf := startPieces_suffix Dd.progOf Dd.addrOf p starts st hst
    rw [hq1, hlenq]
    cases hb : readEnd (Dd.prog p) st.2.2.1
    · have : n = st.1.2 := by
        simp only [hndef, readPorts, hb, Bool.false_eq_true, ↓reduceIte, portWordAt]
        exact hpre
      simp only [hq2, hb, Bool.false_eq_true, ↓reduceIte]
      omega
    · have : n = ((Dd.words p).word (Dd.addrOf p st.1.1)).length - 1 - st.1.2 := by
        simp only [hndef, readPorts, hb, ↓reduceIte, portWordAt, length_dualWord]
        exact hsuf
      simp only [hq2, hb, ↓reduceIte]
      omega
  obtain ⟨hpl, hn⟩ := hplace
  have hstq : (q.1, if q.2 then (Dd.segsAt p (Dd.addrOf p q.1)).length - 1 - n else n) = st.1 :=
    Prod.ext hq1 hpl
  obtain ⟨ℓ, -, hℓ⟩ := labelStarts_label hs
  have hpl' : pieceLabel (Dd.prog p) st = ℓ := by
    have hst' : st ∈ startPieces Dd.progOf wrapperAddr p := by rw [← haddr]; exact hst
    have := pieceLabel_startPieces (progOf := Dd.progOf) hprog p hst' hℓ
    simpa [pieceLabel, ReplayDeco.prog, haddr] using this
  have hread : Dd.readRun p q n := by
    unfold ReplayDeco.readRun
    rw [hstq]
    exact hs
  have hreset : Dd.resetRun NT p q n := by
    refine ⟨hread, fun lab hlab => ?_⟩
    rw [hstq, hℓ] at hlab
    obtain rfl := Option.some.inj hlab
    rw [← hpl']
    exact hfresh
  have hidx : (if readEnd (Dd.prog p) st.2.2.1 then (Dd.segsAt p (Dd.addrOf p st.1.1)).length - 1 - st.1.2
      else st.1.2) = n := by
    rw [← hpl]
    have hn' : n < (Dd.segsAt p (Dd.addrOf p st.1.1)).length := hlenq ▸ hn
    rw [hq1, hq2]
    cases readEnd (Dd.prog p) st.2.2.1
    · simp
    · simp only [↓reduceIte]
      omega
  have hent : ((Dd.portSegs p q)[n]'hn).2.2.1 = false :=
    hend st hst _ (by rw [hidx]; exact List.getElem?_eq_getElem hn)
  refine ⟨hn, hent, (Dd.resetFlags_getD NT p q n).mpr ⟨hn, hreset⟩, ?_⟩
  -- the letter of the run carries the label of the read
  have hentD : (Dd.entOf p q).getD n false = true := by
    rw [Dd.entOf_eq, List.getD_eq_getElem _ _ (by simpa using hn)]
    simp [hent]
  obtain ⟨st', hst', hport, hn', t, ht, -, hlab⟩ := hruns v hv q hq n hn hentD
    ((Dd.readFlags_getD p q n).mpr ⟨hn, hread⟩)
  have h1 : st'.1.1 = q.1 := by rw [← hport]; rfl
  have h2 : readEnd (compressDeco Dd.progOf Dd.addrOf p) st'.2.2.1 = q.2 := by rw [← hport]; rfl
  have hsame := startPieces_place Dd.progOf Dd.addrOf (Dd.segsAt p) p starts inWord st' hst'
    (by rw [hport]; exact hone q hq) (by rw [h1]; exact hW q hq) n
    (by rw [hport]; exact hn) (by rw [hport]; exact hn')
  rw [h1, h2] at hsame
  have hsame' : st'.1 = st.1 := hsame.trans hstq
  have hpl'' : pieceLabel (Dd.prog p) st' = ℓ := by
    have hst'' : st' ∈ startPieces Dd.progOf wrapperAddr p := by rw [← haddr]; exact hst'
    have := pieceLabel_startPieces (progOf := Dd.progOf) hprog p hst'' (hsame' ▸ hℓ)
    simpa [pieceLabel, ReplayDeco.prog, haddr] using this
  rw [hpl', ← hpl'']
  unfold pieceLabel
  rw [← hlab]
  simp [posLabel, ht]

end ResetReads

section DecoReads

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (TR : ReplayTable K) (Dd : ReplayDeco)

/-- **Every read start of a node at a label no node starts has a carried entry under the unit**
(Lemma 14.34): at a decorated replay as in `decoRd_readAt`, at a node whose members are those given with its runs
entering at reset runs set to the unit, the read layer of the start carries its read at its variable under the unit,
and the letter read carries the label of the start. -/
theorem decoReads_witness (hprog : ∀ p, ∃ more, Dd.progOf p = ribbonProgram p ++ more)
    (haddr : Dd.addrOf = wrapperAddr) (p : MacroState) (hruns : Dd.DecoReadRuns p) (hend : Dd.DecoReadEnd p)
    (starts : ∀ s ∈ labelStarts p, Dd.addrOf p s.1 < (Dd.progOf p).length)
    (inWord : ∀ s ∈ labelStarts p, s.2 < ((eraseDecorated (Dd.progOf p)).word (Dd.addrOf p s.1)).length)
    (v : MacroVertex) (hv : v ∈ p.1.2.2) (hnd : v.2.Nodup)
    (hone : ∀ q ∈ v.2, ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1)
    (hW : ∀ q ∈ v.2, ((Dd.words p).word (Dd.addrOf p q.1)).length = (Dd.segsAt p (Dd.addrOf p q.1)).length)
    (mss₀ : List (List AccTerm)) (hlen : List.Forall₂ (fun q ms => ms.length = (Dd.portSegs p q).length) v.2 mss₀)
    (hmem : nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (decoRd NT Dd) p v =
      enterFrames (Dd.portSegs p) (decoRd NT Dd p) 0 v.2 mss₀) :
    ∀ s ∈ readsMarks (Dd.prog p) (readEnd (Dd.prog p)) v.2
        (nodeReadsBaseF NT TR Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v) (startPieces Dd.progOf Dd.addrOf p),
      ¬ Dd.NodeStarted NT p s.1 → ∃ e ∈ decoReadsCarried X NT TR Dd p v,
        e.2.2 = s.2 ∧ e.1 = .one ∧ posLabel (Dd.prog p) e.2.1 = s.1 := by
  classical
  intro s hs hfresh
  have hs' : s ∈ (readsMarks (Dd.prog p) (readEnd (Dd.prog p)) v.2
      (nVars (nodeExprC NT TR p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p)
        (cutCapsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p) v)) (startPieces Dd.progOf Dd.addrOf p)).filter
      (fun m => !decide (Dd.NodeStarted NT p m.1)) := by
    rw [← nodeReadsBaseF_eq NT TR Dd p v]
    exact List.mem_filter.mpr ⟨hs, by simpa using hfresh⟩
  have key := readsMarks_witness (Dd.prog p) (Dd.portSegs p) (decoRd NT Dd p) (Dd.words p)
    (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p)) (Dd.progOf p).length (Dd.addrOf p)
    (fun lab => !decide (Dd.NodeStarted NT p lab)) v.2 hnd mss₀ hlen hone (startPieces Dd.progOf Dd.addrOf p)
    (nodeExprC NT TR p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p)
      (cutCapsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p) v)
    (fun st hst hq hk => decoRd_readAt NT Dd hprog haddr p hruns hend starts inWord v hv hone hW st hst hq
      (by simpa using hk)) s hs'
  unfold decoReadsCarried
  rw [hmem]
  exact key

end DecoReads

/-! ## The typing starts of the route -/

section RouteNodes

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))
  (TL : LiftedLetters RT (routeRd X).letters H) (lo : Letter → Fin (routeRd X).letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
  {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv pvO : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (st : ℕ × ℕ → H × Fin (routeRd X).letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr (routeRd X).signature → H)
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (Ds : DecoReading (routeRd X)) (ν : ℕ → H) (pl : H → ℕ × Bool → H)

without_info_trees
open scoped Notation.𝒦
without_info_trees
open scoped Notation.𝔇
without_info_trees
open scoped Notation.𝔭
without_info_trees
open scoped Notation.𝓷𝓽
without_info_trees
open scoped Notation.𝒯
without_info_trees
open scoped Notation.𝒲
without_info_trees
open scoped Notation.calP
without_info_trees
open scoped Notation.𝓢
without_info_trees
open scoped Notation.𝓐
without_info_trees
open scoped Notation.𝓡𝓐
without_info_trees
open scoped Notation.𝓒
without_info_trees
open scoped Notation.𝓔₀
without_info_trees
open scoped Notation.𝓁
without_info_trees
open scoped Notation.«𝑒»
without_info_trees
open scoped Notation.«𝑠»
without_info_trees
open scoped Notation.𝒸𝓌ₒ
without_info_trees
open scoped Notation.𝒸𝓋ₒ
without_info_trees
open scoped Notation.𝒸𝓌
without_info_trees
open scoped Notation.𝒸𝓋
without_info_trees
open scoped Notation.𝓡
without_info_trees
open scoped Notation.𝓦_lifted
without_info_trees
open scoped Notation.𝒜
without_info_trees
open scoped Notation.𝒱
without_info_trees
open scoped Notation.𝒞_lifted
without_info_trees
open scoped Notation.𝒸𝓁
without_info_trees
open scoped Notation.𝔑
without_info_trees
open scoped Notation.𝒩
without_info_trees
open scoped Notation.𝒮𝒩
without_info_trees
open scoped Notation.𝔩

without_info_trees
open scoped Notation.𝒞𝓡
without_info_trees
open scoped Notation.𝒻𝒲
without_info_trees
open scoped Notation.𝒩𝓘
without_info_trees
open scoped Notation.𝒻𝒲𝓘
without_info_trees
open scoped Notation.𝒻𝓜
without_info_trees
open scoped Notation.𝔐

without_info_trees
open scoped Notation.ℭ
without_info_trees
open scoped Notation.𝒫𝒞
without_info_trees
open scoped Notation.𝒫ℛ
without_info_trees
open scoped Notation.ℛ𝒟
without_info_trees
open scoped Notation.𝒪
without_info_trees
open scoped Notation.𝒮

without_info_trees
omit [Fintype H] in
include D₀ in
/-- **The typing starts of a coupon node of the route read the starts of their labels at the typed
datum** (Lemma 14.34): every carried entry of the node at a typing start reads a letter of the kind
of its variable labelled by
the start, under a member whose product with the value of its decorations is the unit. The starts of its leaving
letters are carried by its reader layer under the unit (`couponMarks_witness`), its reads of labels no node starts by
their read layers at reset runs (`decoReads_witness`), and the program of the route has no decorations. -/
theorem routeCoupon_starts {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    ∀ v ∈ (𝔭).1.2.2, ∀ l, v.1 = .inl l → ∀ s ∈ (𝔐 v).1, ∀ e ∈ (𝒩 v).2.2.2, e.2.2 = s.2 →
      ∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
        (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some (some ((routeEx X).letterOf t'.1)) ∧ t'.2.1 = s.1 ∧
          e.1.eval leaf fr * decoPairU hτ.act hτ.mul pv t' = 1 := by
  classical
  intro v hv l hl
  have hB0 := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hrow : v.2.Nodup := (List.nodup_flatMap.mp hB0.ports).1 _ hv
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have starts : ∀ s ∈ labelStarts 𝔭, 𝓐 s.1 < ((routeDeco X p).progOf 𝔭).length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) 𝔭 s.1
  have inWord : ∀ s ∈ labelStarts 𝔭,
      s.2 < ((eraseDecorated ((routeDeco X p).progOf 𝔭)).word (𝓐 s.1)).length := by
    intro s hs
    obtain ⟨he, hlt⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
    rw [← compressWords_word _ _ _ starts (starts s hs), routeDeco_ribbonWord X p hT'.history he]
    exact hlt
  have hone : ∀ q ∈ v.2, ∀ σ ∈ (routeDeco X p).portSegs 𝔭 q, (𝒫).len σ.1 = 1 :=
    fun q _ => CutGraph.len_portSegs_derived 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭 q
  have hW : ∀ q ∈ v.2, ((𝒲).word (𝓐 q.1)).length = (𝓢 (𝓐 q.1)).length :=
    fun q _ => length_words_derived 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭 q.1
  obtain ⟨hl1, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
  refine startsTD_of_witness hτ.act hτ.mul pv (routeEx X).letterOf 𝒫
    (derivedDeco_plain 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭) (𝒩 v).1 (𝒩 v).2.2.2 (𝔐 v).1
    (routeCoupon_carried_uniq X tabVOf hT hprobes typed hlabels hLC v hv l hl)
    (fun e he => (routeCoupon_entries X tabVOf hT hprobes typed hlabels hLC D₀ v hv l hl e he).1) leaf fr ?_
  intro s hs
  have hcar : (𝒩 v).2.2.2 = decoNodeCarried (routeEx X) 𝓷𝓽 𝒯 𝔇 𝔭 v := rfl
  rw [hcar, decoNodeCarried_coupon (routeEx X) 𝓷𝓽 𝒯 𝔇 𝔭 v l hl]
  unfold decoTypingNodeMarks at hs
  obtain ⟨hs1, hs2⟩ := mem_typingMarks.mp hs
  rw [nodeMarksOfF_split, List.mem_append] at hs1
  rcases hs1 with hown | hrd
  · -- a start of a leaving letter
    obtain ⟨kind, row⟩ := v
    obtain rfl : kind = .inl l := hl
    have hown' : s ∈ couponMarks 𝒫 1 (row.flatMap (portSegsAt 𝓢 𝓐)) := by
      simpa [nodeStartMarksF, hl1] using hown
    obtain ⟨e, he, h1, h2, h3⟩ := couponMarks_witness 𝒫 (portSegsAt 𝓢 𝓐) (decoRd 𝓷𝓽 𝔇 𝔭) row
      (fun σ hσ => by
        obtain ⟨q, hq, hσ⟩ := List.mem_flatMap.mp hσ
        exact hone q hq σ hσ) s hown'
    exact ⟨e, List.mem_append_left _ he, h1, by rw [h2]; rfl, h3⟩
  · -- a read of a label no node starts
    have hge : nodeReadsBaseF 𝓷𝓽 𝒯 (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt 𝔭 v ≤ s.2 := by
      rw [readsMarks_eq_zipIdx'] at hrd
      obtain ⟨si, -, rfl⟩ := List.mem_map.mp hrd
      exact Nat.le_add_right _ _
    have hfresh : ¬ (routeDeco X p).NodeStarted 𝓷𝓽 𝔭 s.1 := by
      rcases hs2 with h | h
      · omega
      · simpa using h
    have hlen : List.Forall₂ (fun q ms => ms.length = ((routeDeco X p).portSegs 𝔭 q).length) v.2
        (v.2.map fun q => List.replicate ((routeDeco X p).portSegs 𝔭 q).length AccTerm.one) := by
      clear hs hs2 hrd hge hfresh hone hW hrow
      induction v.2 with
      | nil => exact .nil
      | cons q row ih => exact .cons (by simp) ih
    have hmem : nodePortsOf 𝓷𝓽 (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt
        (routeDeco X p).segsAt 𝒸𝓌ₒ 𝒸𝓋ₒ (decoRd 𝓷𝓽 𝔇) 𝔭 v =
        enterFrames ((routeDeco X p).portSegs 𝔭) (decoRd 𝓷𝓽 𝔇 𝔭) 0 v.2
          (v.2.map fun q => List.replicate ((routeDeco X p).portSegs 𝔭 q).length AccTerm.one) := by
      simp only [nodePortsOf, hl, couponMembers]
    obtain ⟨e, he, h1, h2, h3⟩ := decoReads_witness (routeEx X) 𝓷𝓽 𝒯 𝔇
      (fun p'' => derivedProg_eq _ p'') rfl 𝔭 (derivedDeco_readRuns 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭)
      (derivedDeco_readEnd 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭) starts inWord v hv hrow hone hW _ hlen hmem s hrd
      hfresh
    exact ⟨e, List.mem_append_right _ he, h1, by rw [h2]; rfl, h3⟩

without_info_trees
omit [Fintype H] in
include D₀ letterCup in
/-- **The typing starts of an owner of the route read the starts of their labels at the typed
datum** (Section 12): every carried entry of the owner at a typing start reads a letter of the kind
of its variable labelled
by the start, under a member whose product with the value of its decorations is the unit: the members of the own
starts of its recipe are the unit in every group (`routeOwner_startOne`). Its reads of labels no node starts are
carried by their read layers at reset runs under the unit (`decoReads_witness`), and the program of the route has no
decorations. -/
theorem routeOwner_starts {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (v : MacroVertex) (hv : v ∈ (𝔭).1.2.2) (recipe : Recipe) (hrc : v.1 = .inr recipe)
    (hW : WordsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 recipe)
    (hA : AtomsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X) TableOK recipe 0 0 [])
    (hsrc : recipe.segSrc 𝓢 𝓡𝓐 = [])
    (htgt : (recipe.segTgt 𝓢 𝓡𝓐).map segKey = (v.2.flatMap (portSegsAt 𝓢 𝓐)).map segKey)
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    ∀ s ∈ (𝔐 v).1, ∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, e.2.2 = s.2 →
      ∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
        (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some (some ((routeEx X).letterOf t'.1)) ∧ t'.2.1 = s.1 ∧
          e.1.eval leaf fr * decoPairU hτ.act hτ.mul pv t' = 1 := by
  classical
  have hB0 := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hrow : v.2.Nodup := (List.nodup_flatMap.mp hB0.ports).1 _ hv
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have starts : ∀ s ∈ labelStarts 𝔭, 𝓐 s.1 < ((routeDeco X p).progOf 𝔭).length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) 𝔭 s.1
  have inWord : ∀ s ∈ labelStarts 𝔭,
      s.2 < ((eraseDecorated ((routeDeco X p).progOf 𝔭)).word (𝓐 s.1)).length := by
    intro s hs
    obtain ⟨he, hlt⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
    rw [← compressWords_word _ _ _ starts (starts s hs), routeDeco_ribbonWord X p hT'.history he]
    exact hlt
  have hone1 : ∀ q ∈ v.2, ∀ σ ∈ (routeDeco X p).portSegs 𝔭 q, (𝒫).len σ.1 = 1 :=
    fun q _ => CutGraph.len_portSegs_derived 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭 q
  have hWd : ∀ q ∈ v.2, ((𝒲).word (𝓐 q.1)).length = (𝓢 (𝓐 q.1)).length :=
    fun q _ => length_words_derived 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭 q.1
  refine startsTD_of_witness hτ.act hτ.mul pv (routeEx X).letterOf 𝒫
    (derivedDeco_plain 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭) (𝒩 v).1 ((𝒫ℛ v recipe) ++ ℛ𝒟 v) (𝔐 v).1
    (routeOwner_carried_uniq X tabVOf hT hshapes TableOK v hv recipe hrc hW hA hsrc)
    (routeOwner_entries_kind X tabVOf letterCup hT hprobes typed hlabels hLC D₀ TableOK v hv recipe hrc hW hA hsrc
      htgt).1
    leaf fr ?_
  intro s hs
  unfold decoTypingNodeMarks at hs
  obtain ⟨hs1, hs2⟩ := mem_typingMarks.mp hs
  rw [nodeMarksOfF_split, List.mem_append] at hs1
  rcases hs1 with hown | hrd
  · -- an own start of the recipe
    have hown' : s ∈ startMarks 𝒫 (𝒫ℛ v recipe) (recipeStartF 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 recipe 0) := by
      obtain ⟨kind, row⟩ := v
      obtain rfl : kind = .inr recipe := hrc
      simpa [nodeStartMarksF] using hown
    obtain ⟨e, he, hst, rfl⟩ := (mem_startMarks 𝒫).mp hown'
    exact ⟨e, List.mem_append_left _ he, rfl, routeOwner_startOne X _ hT hprobes typed hlabels hLC hshapes tabVOf
      TableOK v hv recipe hrc hW hA hsrc e he hst leaf fr, rfl⟩
  · -- a read of a label no node starts
    have hge : nodeReadsBaseF 𝓷𝓽 𝒯 (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt 𝔭 v ≤ s.2 := by
      rw [readsMarks_eq_zipIdx'] at hrd
      obtain ⟨si, -, rfl⟩ := List.mem_map.mp hrd
      exact Nat.le_add_right _ _
    have hfresh : ¬ (routeDeco X p).NodeStarted 𝓷𝓽 𝔭 s.1 := by
      rcases hs2 with h | h
      · omega
      · simpa using h
    have hl0 : ([] : List AccTerm).length = (recipe.segSrc 𝓢 𝓡𝓐).length := by rw [hsrc]; rfl
    have hmemLen : (memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) recipe 0 0 []).length =
        (v.2.flatMap (portSegsAt 𝓢 𝓐)).length := by
      rw [length_memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 _ _ _ (routeRail X) 𝒫 (routeEx X) 𝒦 _ recipe 0 0 [] hW hA hl0,
        length_eq_of_key htgt]
    have hlen := forall₂_splitRuns (portSegsAt 𝓢 𝓐) v.2 _ hmemLen
    have hmem : nodePortsOf 𝓷𝓽 (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt 𝒸𝓌ₒ 𝒸𝓋ₒ (decoRd 𝓷𝓽 𝔇) 𝔭 v =
        enterFrames ((routeDeco X p).portSegs 𝔭) (decoRd 𝓷𝓽 𝔇 𝔭) 0 v.2
          (splitRuns (portSegsAt 𝓢 𝓐) v.2 (memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) recipe 0 0 [])) := by
      simp only [nodePortsOf, hrc, ownerMembers]
    obtain ⟨e, he, h1, h2, h3⟩ := decoReads_witness (routeEx X) 𝓷𝓽 𝒯 𝔇
      (fun p'' => derivedProg_eq _ p'') rfl 𝔭 (derivedDeco_readRuns 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭)
      (derivedDeco_readEnd 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭) starts inWord v hv hrow hone1 hWd _ hlen hmem s
      hrd hfresh
    exact ⟨e, List.mem_append_right _ he, h1, by rw [h2]; rfl, h3⟩

without_info_trees
/-- **The route's typed oracle reads a compatible turn tuple from the carried positions, its typing starts read**: as
`compatZ_routeS`, from `compatZ_routeE_ofCarried`, at admissible values reading a tuple at the lift one at which the
carried positions of the compiled state hold (`hC`). -/
theorem compatZ_routeS_ofCarried [RT.PrincipalReaders] {p : MacroState}
    (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hnd : ((stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
      (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
      (respellState p)).flatMap Prod.fst).Nodup)
    (hperm : ∀ v ∈ (respellState p).1.2.2, PermsL inProgram outP (nodeExprReadsC (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) v))
    (hlo : lo = (routeEx X).letterOf)
    (htabs : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (I : TDInputs TL lo tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ st)
    (sm : Fin (routeRd X).letters → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (hsideH : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH TL lo st (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [])
    (hcoupon : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀ l,
      v.1 = .inl l → (𝓷𝓽).listOne l = false ∧
      ∃ k, (𝓷𝓽).occNode l (rowWord 𝒲 (𝓐) v.2) = some k ∧ (routeRd X).signature.input k = [] ∧
        (routeRd X).signature.output k = (rowWord 𝒲 (𝓐) v.2).map (routeEx X).letterOf ∧ 𝒦 k = false ∧
        (∀ ρ g (τ : TSel (routeRd X).readerCount), TSel.letters τ = (routeRd X).signature.input k →
          (couponOutL ρ k g τ).length = ((routeRd X).signature.output k).length) ∧
        (∀ a ∈ (routeRd X).signature.output k, sm a = false) ∧
        ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 →
          (AdmShift 𝓡 𝒜 b) ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) leaf fr →
          𝒱 ρ leaf (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y →
          (∀ e ∈ carriedAt 𝒫 1 (v.2.flatMap (portSegsAt (𝓢) (𝓐)))
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).flatten ++
              readsCarried 𝒫 (portSegsAt (𝓢) (𝓐)) 𝒲 𝓁 𝑒 𝓔₀ (𝓐) v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) 𝑠 (occExpr k),
            𝒞 ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) →
          ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
            y = (yk :: yo) ++ (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y ∧
            SlotsOf (ls := (routeRd X).signature.output k) yo
              (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)) ∧
            ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) ((routeRd X).signature.output k)
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                  (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)))
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) ((tabVOf 𝔭 v)) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hownerS : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y))
    (hyp : StepHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 𝓦 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀
      𝓐 𝒸𝓁 𝒱 𝒞)
    (capN : CapsRead (routeEx X) 𝒲 letterCup 𝓐 ((𝔭).1.2.2.flatMap (·.2)))
    (hag : AgreeAllL TL outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐 ((routeDeco X p).entOf 𝔭) 𝒸𝓁
      (decoRd 𝓷𝓽 𝔇 𝔭)
      (𝔭).1.ribbonNames.length (𝒮𝒩))
    (Tm : List (ℕ × DecoSel (routeRd X) ℕ)) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      nodeO leaf fr (𝒻𝒲) k)
    (hTyped : TypedRefsLM TL lo hτ pv pvO 𝒫 st Tm
      (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡))
      (𝒞𝓡))
    (hcc : ∀ k < nWord (𝒞𝓡),
      CupCapFollows TL lo 𝒫 (routeEx X) 𝒲 wp outP
        (keyNodeL outP 1 (𝒞𝓡) k).1
        (keyNodeL outP 1 (𝒞𝓡) k).2 ((Tm.lookup k).getD (.lit [])))
    (y : List (Fin d))
    (hA : 𝒜 1 (𝒞𝓡) leaf fr)
    (hR : 𝒱 1 leaf (𝒞𝓡) y)
    (hC : ∀ e ∈ (𝒻𝒲).2.2.2, 𝒞 1 (𝒞𝓡) y e.2.1 e.2.2 (e.1.eval leaf fr)) :
    TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) [] ∧
    ∀ (iv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M → SelWord RT)
      (U : SelWord RT → TSel (routeRd X).readerCount),
    (∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
        (routeTable X (routeTyping X)).transportLabel 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) →
    TL.FlowInputsL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
      (routeTable X (routeTyping X)).transportLabel
      (fun j => U (nodeOL 𝓡 outP iv 1 leaf fr (𝒻𝒲𝓘) j)) 1 (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) 0 [] := by
  subst hlo
  exact compatZ_routeE_ofCarried (X := X) (tabVOf := tabVOf) (TL := TL) (lo := (routeEx X).letterOf) (tl := tl)
    (loT := loT) (hτ := hτ) (pv := pv) (pvO := pvO) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ)
    (st := st) (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup)
    (couponOutL := couponOutL) (tabC := tabC) (tabF := tabF) (ν := ν) (pl := pl) hT hprobes typed hlabels hLC hcapR
    couponLettersL hnd hperm rfl htabs I sm TableOK hsideH hcoupon howner hownerS hyp capN hag Tm leaf fr hTm hTyped hcc
    y hA hR hC

without_info_trees
/-- **The route's typed oracle reads a compatible turn tuple on `Z_*`, its typing starts read**
(Lemmas 14.24, 14.34, 14.36 and 14.37): `compatZ_routeE` with the start conditions of the coupon nodes
(`routeCoupon_starts`) and of the owners (`routeOwner_starts`) closed; the inputs of the transports pass through as in
`compatZ_route`. The carried positions of the compiled state hold there as well (the last conjunct); from them the
compatibility and the inputs follow (`compatZ_routeS_ofCarried`). -/
theorem compatZ_routeS [RT.PrincipalReaders] {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (hTin : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1))[j]? = some s →
      segInFresh (routeTableSide X).NT ((routeDeco X p).segsAt (respellState p)) c.1
        ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j = true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
        ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hnd : ((stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
      (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
      (respellState p)).flatMap Prod.fst).Nodup)
    (hperm : ∀ v ∈ (respellState p).1.2.2, PermsL inProgram outP (nodeExprReadsC (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) v))
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hlo : lo = (routeEx X).letterOf)
    (hPT : ∀ v ∈ (𝔭).1.2.2, ∀ q ∈ v.2, ∀ s ∈ portSegsAt 𝓢 𝓐 q,
      ∃ u, TypesNode TL lo st (fun h => (pv h).right) 𝒫 s.1 u)
    (htabs : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (I : TDInputs TL lo tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ st)
    (sm : Fin (routeRd X).letters → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (hsideH : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH TL lo st (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [])
    (hcoupon : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀ l,
      v.1 = .inl l → (𝓷𝓽).listOne l = false ∧
      ∃ k, (𝓷𝓽).occNode l (rowWord 𝒲 (𝓐) v.2) = some k ∧ (routeRd X).signature.input k = [] ∧
        (routeRd X).signature.output k = (rowWord 𝒲 (𝓐) v.2).map (routeEx X).letterOf ∧ 𝒦 k = false ∧
        (∀ ρ g (τ : TSel (routeRd X).readerCount), TSel.letters τ = (routeRd X).signature.input k →
          (couponOutL ρ k g τ).length = ((routeRd X).signature.output k).length) ∧
        (∀ a ∈ (routeRd X).signature.output k, sm a = false) ∧
        ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 →
          (AdmShift 𝓡 𝒜 b) ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) leaf fr →
          𝒱 ρ leaf (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y →
          (∀ e ∈ carriedAt 𝒫 1 (v.2.flatMap (portSegsAt (𝓢) (𝓐)))
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).flatten ++
              readsCarried 𝒫 (portSegsAt (𝓢) (𝓐)) 𝒲 𝓁 𝑒 𝓔₀ (𝓐) v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) 𝑠 (occExpr k),
            𝒞 ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) →
          ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
            y = (yk :: yo) ++ (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y ∧
            SlotsOf (ls := (routeRd X).signature.output k) yo
              (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)) ∧
            ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) ((routeRd X).signature.output k)
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                  (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)))
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) ((tabVOf 𝔭 v)) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hownerS : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y))
    (hyp : StepHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 𝓦 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀
      𝓐 𝒸𝓁 𝒱 𝒞)
    (hypL : LiveHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐
      ((routeDeco X p).entOf 𝔭) ((routeDeco X p).rrOf 𝔭) 𝒱 𝒞)
    (capN : CapsRead (routeEx X) 𝒲 letterCup 𝓐 ((𝔭).1.2.2.flatMap (·.2)))
    (hag : AgreeAllL TL outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐 ((routeDeco X p).entOf 𝔭) 𝒸𝓁
      (decoRd 𝓷𝓽 𝔇 𝔭)
      (𝔭).1.ribbonNames.length (𝒮𝒩))
    (hlv : LiveAllL TL outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐 ((routeDeco X p).entOf 𝔭) 𝒞
      (𝔭).1.ribbonNames.length (𝒮𝒩))
    (Tm : List (ℕ × DecoSel (routeRd X) ℕ)) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      nodeO leaf fr (𝒻𝒲) k)
    (hTyped : TypedRefsLM TL lo hτ pv pvO 𝒫 st Tm
      (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡))
      (𝒞𝓡))
    (hcc : ∀ k < nWord (𝒞𝓡),
      CupCapFollows TL lo 𝒫 (routeEx X) 𝒲 wp outP
        (keyNodeL outP 1 (𝒞𝓡) k).1
        (keyNodeL outP 1 (𝒞𝓡) k).2 ((Tm.lookup k).getD (.lit [])))
    (y t' : List (Fin d))
    (hA : 𝒜 1 (𝒞𝓡) leaf fr)
    (hR : 𝒱 1 leaf (𝒞𝓡) y)
    (hS : StartPrem (routeEx X) 𝒲 letterCup D₀
      (𝒻𝓜).2
      (𝒞𝓡) y t')
    (ht' : t'.length = nTurns (routeEx X) 𝒲 letterCup (𝒞𝓡))
    (hc' : TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y t' []) :
    TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) [] ∧
    (∀ (iv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M → SelWord RT)
      (U : SelWord RT → TSel (routeRd X).readerCount),
    (∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
        (routeTable X (routeTyping X)).transportLabel 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) →
    TL.FlowInputsL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
      (routeTable X (routeTyping X)).transportLabel
      (fun j => U (nodeOL 𝓡 outP iv 1 leaf fr (𝒻𝒲𝓘) j)) 1 (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) 0 []) ∧
    ∀ e ∈ (𝒻𝒲).2.2.2, 𝒞 1 (𝒞𝓡) y e.2.1 e.2.2 (e.1.eval leaf fr) := by
  subst hlo
  exact compatZ_routeE (X := X) (tabVOf := tabVOf) (TL := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT)
    (hτ := hτ) (pv := pv) (pvO := pvO) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (st := st)
    (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup)
    (couponOutL := couponOutL) (tabC := tabC) (tabF := tabF) (ν := ν) (pl := pl) hT hprobes typed
    hlabels hLC hshapes hcapR hTin couponLettersL hnd hperm hpos rfl hPT
    (fun v hv l hl _ _ leaf fr _ => routeCoupon_starts (X := X) (tabVOf := tabVOf) (TL := TL) (hτ := hτ) (pv := pv)
        (D₀ := D₀)
      hT hprobes typed hlabels hLC leaf fr v hv l hl)
    htabs
    (fun v hv recipe hrc _ _ leaf fr _ => by
      obtain ⟨hW, hA', hsrc, htgt⟩ := howner v hv recipe hrc
      exact routeOwner_starts (X := X) (tabVOf := tabVOf) (TL := TL) (letterCup := letterCup) (hτ := hτ) (pv := pv)
        (D₀ := D₀)
        hT hprobes typed hlabels hLC hshapes TableOK v hv recipe hrc hW hA' hsrc htgt leaf fr)
    I sm TableOK hsideH hcoupon howner hownerS hyp hypL capN hag hlv Tm leaf fr hTm hTyped hcc y t' hA hR hS ht' hc'

end RouteNodes

end SymPlGH.Record.Direct
