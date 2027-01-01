module

public import SymPlGH.Even.Direct.RegionStepLabels
public import SymPlGH.Even.Direct.Replay.ReplayLengths
public import SymPlGH.Even.Direct.Replay.ReplayElimOK
public import SymPlGH.Even.Direct.JunctionOwnerLabels
public import SymPlGH.Even.Direct.Replay.ReplayLabelPassages

/-!
# The node starts of a terminal state are distinct places

Lemma 14.23 (a strand has one start), Lemma 14.34.

A letter of a ribbon leaves a node at one end of the ribbon only: the labels of the two ends are dual
(`portLabels_flip`), and the dual flips the leaving flag (`not_mem_leavingPlaces_both`). When the replay of the starts
reproduces the ribbons, every port reads as many labels as places, so the places at which a node starts strands are
leaving places of its ports (`nodeStartsAt_sublist`), and the leaving places of two distinct ports are apart. So the
node starts of a well-formed drawing with opposite ends whose replay reproduces its ribbons, in particular of a
terminal state, are distinct places (`nodeStartPlaces_nodup`, `nodeStartPlaces_nodup_of_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Lists -/

/-- **The entries picked at the indices where a paired list passes a test** are among the entries paired with a passing
entry. -/
theorem pick_sublist {α β : Type} (g : β → Bool) :
    ∀ (A : List α) (B : List β) (P : ℕ → Bool), A.length = B.length →
      (∀ j, P j = true → B[j]?.map g = some true) →
      List.Sublist (((List.range A.length).filter P).filterMap (fun j => A[j]?))
        ((A.zip B).filterMap fun z => if g z.2 then some z.1 else none)
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, h, _ => absurd h (by simp)
  | a :: A, b :: B, P, h, hP => by
      have hl : A.length = B.length := by simpa using h
      have ih := pick_sublist g A B (fun j => P (j + 1)) hl fun j hj => by simpa using hP (j + 1) hj
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      simp only [List.zip_cons_cons, List.filterMap_cons]
      by_cases h0 : P 0 = true
      · have hg : g b = true := by simpa using hP 0 h0
        simp only [h0, ↓reduceIte, List.filterMap_cons, List.getElem?_cons_zero, hg, List.filterMap_map]
        exact List.Sublist.cons_cons a (by simpa [Function.comp_def] using ih)
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.filterMap_map]
        by_cases hg : g b = true
        · simp only [hg, ↓reduceIte]
          exact List.Sublist.cons a (by simpa [Function.comp_def] using ih)
        · simp only [hg, Bool.false_eq_true, ↓reduceIte]
          simpa [Function.comp_def] using ih

/-- **The entries paired with a passing entry** are a sublist of the first list. -/
theorem filterMap_zip_sublist {α β : Type} (c : β → Bool) :
    ∀ (A : List α) (B : List β), List.Sublist ((A.zip B).filterMap fun z => if c z.2 then some z.1 else none) A
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: A, b :: B => by
      simp only [List.zip_cons_cons, List.filterMap_cons]
      by_cases hc : c b = true
      · simp only [hc, ↓reduceIte]
        exact List.Sublist.cons_cons a (filterMap_zip_sublist c A B)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact List.Sublist.cons a (filterMap_zip_sublist c A B)

/-- Zipping two concatenations of lists of equal lengths zips the parts. -/
theorem zip_flatMap {γ α β : Type} (f : γ → List α) (h : γ → List β) :
    ∀ qs : List γ, (∀ q ∈ qs, (f q).length = (h q).length) →
      (qs.flatMap f).zip (qs.flatMap h) = qs.flatMap fun q => (f q).zip (h q)
  | [], _ => rfl
  | q :: qs, H => by
      simp only [List.flatMap_cons]
      rw [List.zip_append (H q List.mem_cons_self),
        zip_flatMap f h qs fun q' hq' => H q' (List.mem_cons_of_mem _ hq')]

/-! ## The leaving places of a port -/

/-- **The leaving places of a port**: its places whose label leaves the node at the port. -/
def leavingPlaces (p : MacroState) (q : ℕ × Bool) : List (ℕ × ℕ) :=
  ((portPlaces p q).zip (portLabels p q)).filterMap fun z => if z.2.2.2 then some z.1 else none

/-- The places of a port are those of its ribbon, each once. -/
alias portPlaces_nodup := SymPlGH.Record.Direct.nodup_portPlaces

/-- The leaving places of a port are distinct. -/
theorem leavingPlaces_nodup (p : MacroState) (q : ℕ × Bool) : (leavingPlaces p q).Nodup :=
  (portPlaces_nodup p q).sublist (filterMap_zip_sublist (fun l : LabelSeg => l.2.2) _ _)

/-- A leaving place of a port is a place of its ribbon. -/
theorem fst_of_mem_leavingPlaces {p : MacroState} {q : ℕ × Bool} {x : ℕ × ℕ} (hx : x ∈ leavingPlaces p q) :
    x.1 = q.1 := by
  have hp := (filterMap_zip_sublist (fun l : LabelSeg => l.2.2) _ _).subset hx
  unfold portPlaces at hp
  split_ifs at hp <;> simp only [List.mem_reverse, List.mem_map, List.mem_range] at hp <;>
    obtain ⟨j, -, rfl⟩ := hp <;> rfl

/-- **The leaving places at the `false` end**: the letters whose label leaves there. -/
theorem mem_leavingPlaces_false {p : MacroState} {e : ℕ} {x : ℕ × ℕ} (hx : x ∈ leavingPlaces p (e, false)) :
    ∃ i, ∃ hi : i < (portLabels p (e, false)).length, x = (e, i) ∧ ((portLabels p (e, false))[i]).2.2 = true := by
  obtain ⟨z, hz, hzx⟩ := List.mem_filterMap.mp hx
  split_ifs at hzx with hc
  obtain rfl := Option.some.inj hzx
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hz
  obtain ⟨hA, hL⟩ := List.getElem?_zip_eq_some.mp hk
  obtain ⟨hkL, hgetL⟩ := List.getElem?_eq_some_iff.mp hL
  refine ⟨k, hkL, ?_, by rw [hgetL]; exact hc⟩
  unfold portPlaces at hA
  simp only [Bool.false_eq_true, ↓reduceIte] at hA
  obtain ⟨hkA, hgetA⟩ := List.getElem?_eq_some_iff.mp hA
  rw [List.getElem_map, List.getElem_range] at hgetA
  exact hgetA.symm

/-- **The leaving places at the `true` end**: the letters whose label does not leave at the `false` end. -/
theorem mem_leavingPlaces_true {p : MacroState} {e : ℕ} {x : ℕ × ℕ}
    (hlen : (portLabels p (e, false)).length = (macroWord p.1 e).length) (hx : x ∈ leavingPlaces p (e, true)) :
    ∃ i, ∃ hi : i < (portLabels p (e, false)).length, x = (e, i) ∧ ((portLabels p (e, false))[i]).2.2 = false := by
  obtain ⟨z, hz, hzx⟩ := List.mem_filterMap.mp hx
  split_ifs at hzx with hc
  obtain rfl := Option.some.inj hzx
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hz
  obtain ⟨hA, hL⟩ := List.getElem?_zip_eq_some.mp hk
  rw [show (e, true) = (e, !false) from rfl, portLabels_flip] at hL
  unfold dualLabels at hL
  obtain ⟨hk₁, hget⟩ := List.getElem?_eq_some_iff.mp hL
  have hkL : k < (portLabels p (e, false)).length := by simpa using hk₁
  rw [List.getElem_reverse, List.getElem_map] at hget
  refine ⟨(portLabels p (e, false)).length - 1 - k, by omega, ?_, ?_⟩
  · unfold portPlaces at hA
    simp only [↓reduceIte] at hA
    obtain ⟨hkA, hgetA⟩ := List.getElem?_eq_some_iff.mp hA
    rw [List.getElem_reverse, List.getElem_map, List.getElem_range] at hgetA
    rw [← hgetA]
    simp only [List.length_map, List.length_range, Prod.mk.injEq, true_and]
    omega
  · rw [← hget] at hc
    simp only [LabelSeg.dual, Bool.not_eq_true'] at hc
    simpa using hc

/-- **A letter leaves at one end of its ribbon only.** -/
theorem not_mem_leavingPlaces_both {p : MacroState} {e : ℕ} {x : ℕ × ℕ}
    (hlen : (portLabels p (e, false)).length = (macroWord p.1 e).length) (h₁ : x ∈ leavingPlaces p (e, false))
    (h₂ : x ∈ leavingPlaces p (e, true)) : False := by
  obtain ⟨i, hi, rfl, hf⟩ := mem_leavingPlaces_false h₁
  obtain ⟨i', hi', e', hf'⟩ := mem_leavingPlaces_true hlen h₂
  obtain rfl : i = i' := (Prod.mk.inj e').2
  rw [hf] at hf'
  exact Bool.noConfusion hf'

/-! ## The node starts -/

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The places at which a node starts strands are leaving places of its ports**, when its ports read as many labels as
places. -/
theorem nodeStartsAt_sublist {p : MacroState} {v : MacroVertex}
    (hlen : ∀ q ∈ v.2, (portPlaces p q).length = (portLabels p q).length) :
    List.Sublist (nodeStartsAt T listOne tsrc p v) (v.2.flatMap (leavingPlaces p)) := by
  obtain ⟨v₁, ports⟩ := v
  cases v₁ with
  | inl l =>
      simp only [nodeStartsAt]
      split_ifs
      · exact List.nil_sublist _
      · exact List.Sublist.refl _
  | inr recipe =>
      simp only [nodeStartsAt]
      have hz := zip_flatMap (portPlaces p) (portLabels p) ports hlen
      have hL : (ports.flatMap (portPlaces p)).length = (ports.flatMap (portLabels p)).length := by
        rw [List.length_flatMap, List.length_flatMap, List.map_congr_left hlen]
      have hr : ports.flatMap (leavingPlaces p) =
          ((ports.flatMap (portPlaces p)).zip (ports.flatMap (portLabels p))).filterMap fun z =>
            if (fun l : LabelSeg => l.2.2) z.2 then some z.1 else none := by
        rw [hz, List.filterMap_flatMap]
        rfl
      rw [hr]
      exact pick_sublist (fun l : LabelSeg => l.2.2) _ _ _ hL fun j hj => by
        simp only [decide_eq_true_eq] at hj
        exact hj.1

/-- **The node starts of a drawing are distinct places** when every port occurs once and reads as many labels as
places, the labels of its `false` end as many as the letters of its ribbon. -/
theorem nodeStartPlaces_nodup {p : MacroState} (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hlen : ∀ q ∈ p.1.2.2.flatMap Prod.snd, (portPlaces p q).length = (portLabels p q).length ∧
      (portLabels p (q.1, false)).length = (macroWord p.1 q.1).length) :
    (nodeStartPlaces T listOne tsrc p).Nodup := by
  have hall : ((p.1.2.2.flatMap Prod.snd).flatMap (leavingPlaces p)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun q _ => leavingPlaces_nodup p q, ?_⟩
    refine (List.nodup_iff_pairwise_ne.mp hports).imp_of_mem fun {q q'} hq hq' hne => ?_
    intro x hx hx'
    have e₁ := fst_of_mem_leavingPlaces hx
    have e₂ := fst_of_mem_leavingPlaces hx'
    obtain ⟨e, b⟩ := q
    obtain ⟨e', b'⟩ := q'
    simp only at e₁ e₂
    obtain rfl : e = e' := e₁.symm.trans e₂
    have hb : b ≠ b' := fun h => hne (by rw [h])
    have hl := (hlen (e, b) hq).2
    cases b <;> cases b'
    · exact hb rfl
    · exact not_mem_leavingPlaces_both hl hx hx'
    · exact not_mem_leavingPlaces_both hl hx' hx
    · exact hb rfl
  rw [nodeStartPlaces_eq]
  refine hall.sublist ?_
  rw [List.flatMap_assoc]
  exact List.Sublist.flatMap_right _ fun v hv =>
    nodeStartsAt_sublist T listOne tsrc fun q hq => (hlen q (List.mem_flatMap.mpr ⟨v, hv, hq⟩)).1

/-- **The node starts of a terminal state are distinct places** (Lemma 14.23: a strand has one start): every port
occurs
once in a well-formed drawing with opposite ends (`ports_nodup_of_opposite`), and the replay of the starts reproduces
the ribbons, so the labels of a port are as many as its places. -/
theorem nodeStartPlaces_nodup_of_terminal {p : MacroState} (wf : p.1.WellFormed) (opp : p.1.OppositeEnds)
    (hist : p.StartsHistory) : (nodeStartPlaces T listOne tsrc p).Nodup := by
  obtain ⟨W, hW, hrep⟩ := hist
  have hlab : ∀ e ∈ p.1.ribbonNames, (portLabels p (e, false)).length = (macroWord p.1 e).length := by
    intro e he
    have h1 : (portLabels p (e, false)).length = (replayRecord (startsLabelled p.strands) p.wiring e).length := by
      simp [portLabels]
    have h2 := congrArg List.length (hrep e he)
    rw [List.length_map] at h2
    rw [h1, hW.replay_length, h2]
  refine nodeStartPlaces_nodup T listOne tsrc (ports_nodup_of_opposite p.1 wf opp) fun q hq => ?_
  obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
  have he := wf.ports v hv q hqv
  refine ⟨?_, hlab q.1 he⟩
  obtain ⟨e, b⟩ := q
  have hP : (portPlaces p (e, b)).length = (macroWord p.1 e).length := by
    unfold portPlaces
    split_ifs <;> simp
  have hL : (portLabels p (e, b)).length = (portLabels p (e, false)).length := by
    cases b
    · rfl
    · rw [show (e, true) = (e, !false) from rfl, portLabels_flip]
      simp [dualLabels]
  rw [hP, hL, hlab e he]

end SymPlGH.Record.Direct
