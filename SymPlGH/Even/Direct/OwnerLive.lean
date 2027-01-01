module

public import SymPlGH.Even.Direct.StrandAgree
public import SymPlGH.Even.Direct.Replay.ReplayLiveKinds
public import SymPlGH.Even.Direct.StrandAgreeCuts
public import SymPlGH.Even.Direct.Table.TableFlowCore

/-!
# The live owners

See Section 12. At an owner, a compatible reading reading
its starts is compared with the oracle reading of the same occurrence values (`exists_oracleReading`: its carried
variables set to the slots of their decorated letters): both agree along the strands of the node (`agree_flow`), so a
leaving letter whose strand reaches an entering letter of smaller rank or a start variable carries the position of the
oracle, which is that of its decorated letter (`agreeOn_leave_of_anchored`); a letter entering at a read run carries
the position of its run, the read starting its strand at the value it reads; an entering letter off the read runs
linked to a leaving one has smaller rank, since moving its frame moves the leaving letter (`rank_lt_of_link`); and when
every entering letter agrees so does every variable linked to an output letter (`agree_var_of_conn`). A node whose
strands connect its leaving letters and its carried variables in this way is live (`liveOK_of_conn`).

A circle of the node cut at a read cap (Lemma 14.34) is read twice by its variable: at its cut, and at its return
to the cap. The oracle reading sets the variable to the slot of the letter read at the cut, so it is compatible only
off the cut pairs (`ElimStateOKF`), and the comparison runs along the links off these pairs (`agree_flowF`). The return
of the circle carries the position of its decorated letter when its variable is linked off the pairs to the slot of
the return (`liveOK_of_connF`): the two readings agree at that slot, where the compatible reading takes the value of
the variable and the oracle the position of the returning letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Anchors

variable {d : ℕ} {code : R.Perms ↪ Fin d} {laws : R.Laws} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)

/-- **An anchor of the strand graph** for the letters and tags of the output letters, the tags `rtags` of the letters
entering at a read run and the start variables: an entering output letter of rank below `r`, of a letter with at most
one slot or entering at a read run, or a start variable. -/
def IsAnchor (lets : List (Fin R.letters)) (tags rtags : List (Bool × ℕ)) (starts : List ℕ) (r : ℕ) :
    PosSrc ⊕ ℕ → Prop
  | .inr m => ∃ h : m < tags.length, tags[m].1 = true ∧ (tags[m].2 < r ∨
      (∀ a, lets[m]? = some a → R.readerCount a ≤ 1) ∨ (rtags[m]?).map Prod.fst = some true)
  | .inl o => ∃ v ∈ starts, o = .var v

/-- **The leaving letters reach anchors** off the pairs `free`: from every leaving output letter a path of links off
the pairs reaches an entering output letter of smaller rank (or of one slot, or entering at a read run) or a start
variable. -/
def LeavingAnchored (c : CExpr R.signature) (tags rtags : List (Bool × ℕ)) (starts : List ℕ) : Prop :=
  ∀ k (hk : k < tags.length), tags[k].1 = false →
    (∀ a, (outLettersC X ws c)[k]? = some a → R.readerCount a ≤ 1) ∨
    ∃ a, IsAnchor (outLettersC X ws c) tags rtags starts tags[k].2 a ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) (.inr k) a

/-- Two words with the same letter of one slot at `m` carry the same position there. -/
theorem posOf_eq_of_one_slot {F F' : SelWord R} {lets : List (Fin R.letters)} (hF : SelWord.letters F = lets)
    (hF' : SelWord.letters F' = lets) {m : ℕ} (hm : m < lets.length)
    (h1 : ∀ a, lets[m]? = some a → R.readerCount a ≤ 1) : R.posOf F m = R.posOf F' m := by
  have hmF : m < F.length := by rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, hF]; exact hm
  have hmF' : m < F'.length := by rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, hF']; exact hm
  have e1 : (F[m]'hmF).1 = lets[m] := by
    have := congrArg (fun L => L[m]?) hF
    simpa [SelWord.letters, List.getElem?_eq_getElem hmF, List.getElem?_eq_getElem hm] using this
  have e2 : (F'[m]'hmF').1 = lets[m] := by
    have := congrArg (fun L => L[m]?) hF'
    simpa [SelWord.letters, List.getElem?_eq_getElem hmF', List.getElem?_eq_getElem hm] using this
  have b1 : ((F[m]'hmF).2 : ℕ) < R.readerCount lets[m] := lt_of_lt_of_eq (F[m]'hmF).2.isLt (congrArg _ e1)
  have b2 : ((F'[m]'hmF').2 : ℕ) < R.readerCount lets[m] := lt_of_lt_of_eq (F'[m]'hmF').2.isLt (congrArg _ e2)
  have hr := h1 _ (List.getElem?_eq_getElem hm)
  simp only [RecordDatum.posOf, List.getElem?_eq_getElem hmF, List.getElem?_eq_getElem hmF', Option.map_some,
    Option.getD_some]
  omega

/-- **The variables reach output letters or start variables off the pairs `free`**: from every variable of `vars` a
path of links off the pairs reaches an output letter or a start variable. -/
def VarsConnF (c : CExpr R.signature) (tags : List (Bool × ℕ)) (starts vars : List ℕ) : Prop :=
  ∀ v ∈ vars, ∃ a, ((∃ m, m < tags.length ∧ a = .inr m) ∨ ∃ w ∈ starts, a = .inl (.var w)) ∧
    Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) (.inl (.var v)) a

end Anchors

/-! ## The letters of a row, run by run -/

section Letters

variable (P : DecoProgram) (D : DecoReading R) (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool)
  (rr : ℕ × Bool → ℕ → ℕ)

/-- **The letters of a list of runs from the run `i0` on**: for every letter, its run, the member of its run and its
decorated letter. -/
def runLetters : ℕ → List (ℕ × Bool) → List AccTerm → List (ℕ × AccTerm × DecoLetter)
  | i0, s :: l, m :: ms => (decoWordAt P s.1 s.2).map (fun t => (i0, m, t)) ++ runLetters (i0 + 1) l ms
  | _, _, _ => []

/-- The tags of the run letters, in closed form. -/
theorem tags_runLetters (q : ℕ × Bool) : ∀ (i0 : ℕ) (l : List (ℕ × Bool)) (ms : List AccTerm), ms.length = l.length →
    (List.zipWith (fun s i => List.replicate (P.len s.1) ((ent q).getD i false, rr q i)) l
      (List.range' i0 l.length)).flatten =
    (runLetters P i0 l ms).map fun x => ((ent q).getD x.1 false, rr q x.1)
  | _, [], [], _ => rfl
  | i0, s :: l, m :: ms, h => by
      have ih := tags_runLetters q (i0 + 1) l ms (by simpa using h)
      simp only [List.length_cons, List.range'_succ, List.zipWith_cons_cons, List.flatten_cons, runLetters,
        List.map_append, List.map_map, ih]
      congr 1
      rw [← length_decoWordAt P s.1 s.2]
      simp [List.map_const', Function.comp_def]
  | _, [], _ :: _, h => absurd h (by simp)
  | _, _ :: _, [], h => absurd h (by simp)

/-- Every run letter has its index in range and its member at that index. -/
theorem mem_runLetters : ∀ (i0 : ℕ) (l : List (ℕ × Bool)) (ms : List AccTerm), ∀ x ∈ runLetters P i0 l ms,
    i0 ≤ x.1 ∧ x.1 < i0 + l.length ∧ x.2.1 = ms.getD (x.1 - i0) .one
  | _, [], _, x, hx => by simp [runLetters] at hx
  | _, _ :: _, [], x, hx => by simp [runLetters] at hx
  | i0, s :: l, m :: ms, x, hx => by
      simp only [runLetters, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨t, -, rfl⟩ | hx
      · simp
      · obtain ⟨h1, h2, h3⟩ := mem_runLetters (i0 + 1) l ms x hx
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [show x.1 - i0 = (x.1 - (i0 + 1)) + 1 by omega]
        simpa using h3

/-- **The letters of a row, run by run**: for every letter, its port index, its port and its run index, the member of
its run and its decorated letter. -/
def rowLetters : ℕ → List (ℕ × Bool) → List (List AccTerm) → List ((ℕ × (ℕ × Bool) × ℕ) × AccTerm × DecoLetter)
  | kp, q :: row, ms :: mss =>
      (runLetters P 0 (portSegsW segs q) ms).map (fun x => ((kp, q, x.1), x.2.1, x.2.2)) ++ rowLetters (kp + 1) row mss
  | _, _, _ => []

/-- The row tags are the tags of the row letters. -/
theorem rowTags_eq_letters : ∀ (kp : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss →
    rowTags P segs ent rr row = (rowLetters P segs kp row mss).map fun x =>
      ((ent x.1.2.1).getD x.1.2.2 false, rr x.1.2.1 x.1.2.2)
  | _, [], [], .nil => rfl
  | kp, q :: row, ms :: mss, .cons h t => by
      rw [rowTags_cons, rowLetters, List.map_append, List.map_map, rowTags_eq_letters (kp + 1) row mss t]
      congr 1
      rw [portTags, List.range_eq_range', tags_runLetters P ent rr q 0 _ ms (by rw [h, length_portSegsW])]
      rfl

/-- The run of a letter of a row is a run of one of its ports, with the member of that run. -/
theorem mem_rowLetters : ∀ (kp : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss →
    ∀ x ∈ rowLetters P segs kp row mss, kp ≤ x.1.1 ∧ row[x.1.1 - kp]? = some x.1.2.1 ∧
      x.1.2.2 < (segs x.1.2.1.1).length ∧ x.2.1 = (mss.getD (x.1.1 - kp) []).getD x.1.2.2 .one
  | _, [], [], .nil, x, hx => by simp [rowLetters] at hx
  | kp, q :: row, ms :: mss, .cons h t, x, hx => by
      simp only [rowLetters, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨x₀, hx₀, rfl⟩ | hx
      · obtain ⟨-, h2, h3⟩ := mem_runLetters P 0 _ ms x₀ hx₀
        rw [length_portSegsW] at h2
        refine ⟨le_rfl, by simp, by simpa using h2, ?_⟩
        simpa using h3
      · obtain ⟨h1, h2, h3, h4⟩ := mem_rowLetters (kp + 1) row mss t x hx
        refine ⟨by omega, ?_, h3, ?_⟩
        · rw [show x.1.1 - kp = (x.1.1 - (kp + 1)) + 1 by omega, List.getElem?_cons_succ]; exact h2
        · rw [show x.1.1 - kp = (x.1.1 - (kp + 1)) + 1 by omega]; simpa using h4

end Letters

/-! ## The frames of a leaving run -/

section Frames

/-- **A slot permutation can move a selected reader off its place** when the letter has two readers: the slot
permutations act transitively on the readers of a letter (`exists_readerAct_eq`). -/
theorem exists_readerAct_ne (g h : R.Perms) (a : Fin R.letters) (x : Fin (R.readerCount a))
    (hn : 2 ≤ R.readerCount a) : ∃ g' : R.Perms, R.readerAct (g' * h) a x ≠ R.readerAct (g * h) a x := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : Fin (R.readerCount a), z ≠ R.readerAct h a x := by
    by_cases h0 : (R.readerAct h a x).val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (by rw [← e])⟩
  obtain ⟨k, hk⟩ := exists_readerAct_eq (R := R) a (R.readerAct h a x) z
  refine ⟨g * k, fun e => ?_⟩
  simp only [mul_assoc, R.readerAct_mul, hk] at e
  exact hz ((R.readerAct g a).injective e)

variable (segs : ℕ → List (ℕ × Bool))

/-- **Distinct runs of a row have distinct indices.** -/
theorem runIndex_injective : ∀ (row : List (ℕ × Bool)) {k i k' i' : ℕ} {q q' : ℕ × Bool},
    row[k]? = some q → i < (segs q.1).length → row[k']? = some q' → i' < (segs q'.1).length →
    runIndex segs row k i = runIndex segs row k' i' → k = k' ∧ i = i'
  | [], _, _, _, _, _, _, hq, _, _, _, _ => by simp at hq
  | p :: row, k, i, k', i', q, q', hq, hi, hq', hi', e => by
      cases k with
      | zero =>
          cases k' with
          | zero => simp only [runIndex_cons_zero] at e; exact ⟨rfl, e⟩
          | succ k' =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
              subst hq
              simp only [runIndex, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil] at e
              omega
      | succ k =>
          cases k' with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hq'
              subst hq'
              simp only [runIndex, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil] at e
              omega
          | succ k' =>
              simp only [List.getElem?_cons_succ] at hq hq'
              have e' : runIndex segs row k i = runIndex segs row k' i' := by
                simp only [runIndex, List.take_succ_cons, List.map_cons, List.sum_cons] at e
                simp only [runIndex]
                omega
              obtain ⟨h1, h2⟩ := runIndex_injective row hq hi hq' hi' e'
              exact ⟨by rw [h1], h2⟩

variable {d : ℕ} {code : R.Perms ↪ Fin d} {laws : R.Laws} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)
  (P : DecoProgram) (D : DecoReading R) (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- **The leaving letters are connected to anchors**, ranks aside: from every leaving output letter of a letter with
two slots or more, a path of links reaches an entering output letter or a start variable. -/
def ConnAnchored (c : CExpr R.signature) (tags : List (Bool × ℕ)) (starts : List ℕ) : Prop :=
  ∀ k (hk : k < tags.length), tags[k].1 = false →
    (∀ a, (outLettersC X ws c)[k]? = some a → R.readerCount a ≤ 1) ∨
    ∃ a, ((∃ m, ∃ hm : m < tags.length, a = .inr m ∧ tags[m].1 = true) ∨ ∃ v ∈ starts, a = .inl (.var v)) ∧
      Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr k) a

/-- **The leaving letters are connected to anchors off the pairs `free`**, ranks aside: from every leaving output
letter of a letter with two slots or more, a path of links off the pairs reaches an entering output letter or a start
variable. -/
def ConnAnchoredF (c : CExpr R.signature) (tags : List (Bool × ℕ)) (starts : List ℕ) : Prop :=
  ∀ k (hk : k < tags.length), tags[k].1 = false →
    (∀ a, (outLettersC X ws c)[k]? = some a → R.readerCount a ≤ 1) ∨
    ∃ a, ((∃ m, ∃ hm : m < tags.length, a = .inr m ∧ tags[m].1 = true) ∨ ∃ v ∈ starts, a = .inl (.var v)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) (.inr k) a

/-- Leaving letters connected to anchors are connected to them off no pair. -/
theorem connAnchoredF_nil {c : CExpr R.signature} {tags : List (Bool × ℕ)} {starts : List ℕ}
    (h : ConnAnchored X ws letterCup carries tabOrig tabSteps c tags starts) :
    ConnAnchoredF X ws letterCup carries tabOrig tabSteps [] c tags starts := by
  unfold ConnAnchoredF
  rw [strandLinkF_nil]
  exact h

end Frames

/-! ## A reading with prescribed values at some variables -/

section Update
/-- In a table with distinct keys, every entry is found by lookup. -/
theorem lookup_eq_of_mem_nodup : ∀ (E : List (ℕ × ℕ)), (E.map Prod.fst).Nodup → ∀ p ∈ E, E.lookup p.1 = some p.2
  | [], _, p, hp => absurd hp List.not_mem_nil
  | e :: E, hnd, p, hp => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [List.lookup]
      · have hne : (p.1 == e.1) = false := beq_false_of_ne fun h => hnd.1 ⟨p, hp, h⟩
        simp only [List.lookup, hne]
        exact lookup_eq_of_mem_nodup E hnd.2 p hp


end Update

/-! ## The carried variables of the reads are distinct -/

section ReadsNodup

variable (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ws : WordProgram)

/-- The variables of the layer carried entries are distinct. -/
theorem layerCarried_nodup (q0 : ℕ × Bool) (n : ℕ) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      ((layerCarried P segsQ q0 n base row mss).map fun e => e.2.2).Nodup
  | _, [], _ => by simp [layerCarried]
  | _, _ :: _, [] => by simp [layerCarried]
  | base, q :: row, ms :: mss => by
      simp only [layerCarried, List.map_append]
      by_cases hq : q = q0
      · simp only [hq, ite_true, List.map_cons, List.map_nil, List.singleton_append, List.nodup_cons]
        refine ⟨fun hm => ?_, layerCarried_nodup q0 n (base + 1) row mss⟩
        obtain ⟨e, he, hev⟩ := List.mem_map.mp hm
        have := layerCarried_vars P segsQ q0 n (base + 1) row mss e he
        omega
      · simp only [hq, ite_false, List.map_nil, List.nil_append, Nat.add_zero]
        exact layerCarried_nodup q0 n base row mss

/-- The variables of the read carried entries are distinct. -/
theorem readsCarried_nodup (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (mss : List (List AccTerm)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      ((readsCarried P segsQ ws letter endOf e0 addr row mss pieces c).map fun e => e.2.2).Nodup ∧
        ∀ e ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces c, nVars c ≤ e.2.2
  | [], _ => by simp [readsCarried]
  | st :: rest, c => by
      by_cases hin : readPort endOf st ∈ row
      · simp only [readsCarried, hin, ite_true, List.map_append]
        obtain ⟨ih1, ih2⟩ := readsCarried_nodup letter endOf e0 addr row mss rest
          (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row))
        have hv := nVars_comp_readLayer c e0 addr (readPort endOf st) (letter (st.2.2.1, endOf st.2.2.1))
          (readPorts st.2 (endOf st.2.2.1)) row
        unfold readPieceOf at ih2
        refine ⟨List.nodup_append.mpr ⟨layerCarried_nodup P segsQ _ _ _ row mss, ih1, ?_⟩, fun e he => ?_⟩
        · intro a ha b hb hab
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
          have h1 := layerCarried_vars P segsQ (readPort endOf st)
            (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length (nVars c) row mss e he
          have h2 := ih2 e' he'
          omega
        · rcases List.mem_append.mp he with he | he
          · exact (layerCarried_vars P segsQ (readPort endOf st)
              (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length (nVars c) row mss e he).1
          · have := ih2 e he
            omega
      · simp only [readsCarried, hin, ite_false]
        exact readsCarried_nodup letter endOf e0 addr row mss rest c

end ReadsNodup

/-! ## A node whose strands are connected is live -/

section Live

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (P : DecoProgram) (D : DecoReading R) (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool)
  (rr : ℕ × Bool → ℕ → ℕ) (free : List ℕ)

end Live

end SymPlGH.Record.Direct
