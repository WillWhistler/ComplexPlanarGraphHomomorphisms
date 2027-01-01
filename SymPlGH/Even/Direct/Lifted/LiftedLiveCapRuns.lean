module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveCapSplit
public import SymPlGH.Even.Direct.Lifted.LiftedElimCap

/-!
# The letters of a run read from a lift, and the read entries of a live cap

Lemma 14.34, read in the labelled frame. A word of decorated letters with members read from a lift
reads every letter at the lift after the letters
before it, so its letter at a place depends only on the letters and on the member at that place
(`readTagged_getElem?_congr`). The decorated word of the runs of a port read from a lift has, at the letter `k`, the
tags of the run of `k`, and its position there depends only on the member of that run (`runSel_letterL`).

At a cap whose two capped ports read the same slots under the members of the two ends of every pair, the read entries
of the cap hold as the carried entries they repeat (`CapLiveL`, the live counterpart of `CapCancelL`: the slots of a
read pair at the lifts move a carried position to the leaving letter).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Letters

variable {R₀ RT : RecordDatum L} (mr : MemberReading R₀ RT) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))

/-- **The letter of a word of decorated letters read from a lift at a place** depends only on the letters of the word
and on the member at that place. -/
theorem readTagged_getElem?_congr : ∀ (l : mr.Lift) (w w' : List (DecoLetter × mr.M)) (k : ℕ),
    w.map Prod.fst = w'.map Prod.fst → (w[k]?).map Prod.snd = (w'[k]?).map Prod.snd →
      (mr.readTagged l w)[k]? = (mr.readTagged l w')[k]?
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, _, h, _ => by simp at h
  | _, _ :: _, [], _, h, _ => by simp at h
  | l, a :: w, b :: w', 0, h, h2 => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h2
      simp only [MemberReading.readTagged, List.getElem?_cons_zero, h.1, h2]
  | l, a :: w, b :: w', k + 1, h, h2 => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.getElem?_cons_succ] at h2
      simp only [MemberReading.readTagged, List.getElem?_cons_succ, h.1]
      exact readTagged_getElem?_congr _ w w' k h.2 h2

/-- The letters of the decorated letters of a list of segments do not depend on the members. -/
theorem map_fst_segTags_congr {G : Type} : ∀ (S : List (ℕ × Bool)) (M M' : List G), S.length ≤ M.length →
    S.length ≤ M'.length → (segTags P S M).map Prod.fst = (segTags P S M').map Prod.fst
  | [], _, _, _, _ => by simp [segTags]
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | s :: S, m :: M, m' :: M', h, h' => by
      have ih := map_fst_segTags_congr S M M' (by simpa using h) (by simpa using h')
      simp only [segTags, List.zipWith_cons_cons, List.flatten_cons, List.map_append, List.map_map] at ih ⊢
      rw [ih]
      rfl

/-- **The letter `k` of a port read from a lift lies in one run** (as `runSel_letter`): its tags are those of the run,
and its position depends only on the member of the run. -/
theorem runSel_letterL (q : ℕ × Bool) {ms ms' : List AccTerm} (hl : ms.length = (segs q.1).length)
    (hl' : ms'.length = (segs q.1).length) (ev ev' : AccTerm → mr.M) (l : mr.Lift) {k : ℕ}
    (hk : k < (mr.den P l ((runSel segs q ms).map ev)).length) :
    ∃ i < (segs q.1).length,
      (∀ (ent' : ℕ × Bool → List Bool) (rr' : ℕ × Bool → ℕ → ℕ),
        (portTags P segs ent' rr' q)[k]? = some ((ent' q).getD i false, rr' q i)) ∧
      (ev (ms.getD i .one) = ev' (ms'.getD i .one) →
        RT.posOf (mr.den P l ((runSel segs q ms).map ev)) k =
          RT.posOf (mr.den P l ((runSel segs q ms').map ev')) k) := by
  have hLl : (portSegsW segs q).length = (segs q.1).length := length_portSegsW segs q
  set S := portSegsW segs q with hS
  have hden : ∀ (e : AccTerm → mr.M) (m : List AccTerm),
      mr.den P l ((runSel segs q m).map e) = mr.readTagged l (segTags P S (m.map e)) := fun e m => by
    rw [runSel_map_any, MemberReading.den_runSel_reading]
    rfl
  have hlenF : ∀ (s : ℕ × Bool) (m : mr.M), ((decoWordAt P s.1 s.2).map fun t => (t, m)).length = P.len s.1 :=
    fun s m => by simp
  have hsum : k < (S.map fun s => P.len s.1).sum := by
    rw [hden, MemberReading.length_readTagged, segTags,
      length_flatten_zipWith_eq _ (fun s => P.len s.1) hlenF _ _ (by simp [hl, hLl])] at hk
    exact hk
  obtain ⟨hi, hk1⟩ := flatten_zipWith_getElem? (fun s m => (decoWordAt P s.1 s.2).map fun t => (t, m))
    (fun s => P.len s.1) hlenF (0, false) (ev .one) S (ms.map ev) k (by simp [hl, hLl]) hsum
  obtain ⟨-, hk2⟩ := flatten_zipWith_getElem? (fun s m => (decoWordAt P s.1 s.2).map fun t => (t, m))
    (fun s => P.len s.1) hlenF (0, false) (ev' .one) S (ms'.map ev') k (by simp [hl', hLl]) hsum
  set b := blockOf (S.map fun s => P.len s.1) k with hb
  have hj : b.2 < P.len (S.getD b.1 (0, false)).1 := by
    obtain ⟨a, ha⟩ : ∃ a, (segTags P S (ms.map ev))[k]? = some a := by
      refine ⟨_, List.getElem?_eq_getElem ?_⟩
      rw [segTags, length_flatten_zipWith_eq _ (fun s => P.len s.1) hlenF _ _ (by simp [hl, hLl])]
      exact hsum
    rw [segTags, hk1] at ha
    have := (List.getElem?_eq_some_iff.mp ha).1
    simpa using this
  refine ⟨b.1, by rw [← hLl]; exact hi, fun ent' rr' => ?_, fun he => ?_⟩
  · obtain ⟨-, hk3⟩ := flatten_zipWith_getElem?
      (fun s i => List.replicate (P.len s.1) ((ent' q).getD i false, rr' q i))
      (fun s => P.len s.1) (fun s i => by simp) (0, false) 0 S (List.range S.length) k (by simp) hsum
    have hr : (List.range S.length).getD b.1 0 = b.1 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]
    rw [portTags, ← hS, hk3, hr]
    exact List.getElem?_replicate_of_lt hj
  · have g1 : (ms.map ev).getD b.1 (ev .one) = ev (ms.getD b.1 .one) := List.getD_map ms AccTerm.one ev
    have g2 : (ms'.map ev').getD b.1 (ev' .one) = ev' (ms'.getD b.1 .one) := List.getD_map ms' AccTerm.one ev'
    have e : (mr.readTagged l (segTags P S (ms.map ev)))[k]? = (mr.readTagged l (segTags P S (ms'.map ev')))[k]? := by
      refine readTagged_getElem?_congr mr l _ _ k
        (map_fst_segTags_congr P S _ _ (by simp [hl, hLl]) (by simp [hl', hLl])) ?_
      rw [segTags, segTags, hk1, hk2, g1, g2, he]
    simp only [RecordDatum.posOf, hden, e]

end Letters

/-! ## The read entries of a live cap -/

section CapLive

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {d : ℕ} (P : DecoProgram) (mr : MemberReading R₀ RT)
  (outP : CExpr R₀.signature → H) (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **The read entries of a cap hold at the lifts when the two ends read the same slots** (the live counterpart of
`CapCancelL`; Lemma 14.34): for a state read at its right lift `ρ`, with the cap at its first two ports
followed by the rest `row`, when the decorated words of the first port under the members of its runs and
under the reversed members of the second port have the same slots, read from the lift of the first port, every read
entry of the cap holds as the carried entry it repeats. -/
def CapLiveL (ρ : H) (row : List (ℕ × Bool)) (p' : ℕ × Bool) (x : NodeWG R₀.signature R₀) : Prop :=
  ∀ (leaf fr : ℕ → mr.M), Adm ρ x.1 leaf fr →
    (mr.den P (pl (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ)) (p'.1, !p'.2))
        ((runSel segs (p'.1, !p'.2) (x.2.1.headD [])).map (AccTerm.eval leaf fr))).map (fun s => (s.2 : ℕ)) =
      (mr.den P (pl (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ)) (p'.1, !p'.2))
        ((runSel segs (p'.1, !p'.2) ((x.2.1.drop 1).headD []).reverse).map (AccTerm.eval leaf fr))).map
          (fun s => (s.2 : ℕ)) →
    ∀ (c : CExpr R₀.signature) (y : List (Fin d)), (∀ e ∈ x.2.2.2, Cr ρ c y e.2.1 e.2.2 (e.1.eval leaf fr)) →
      ∀ e ∈ readEntries segs ent p' x, Cr ρ c y e.2.1 e.2.2 (e.1.eval leaf fr)

end CapLive

end SymPlGH.Record.Direct
