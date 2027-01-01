module

public import SymPlGH.Even.Direct.Replay.ReplayOracleRot

/-!
# The cap keeps the invariant

Lemma 14.23 (the cap of the two ends of a ribbon), Lemmas 14.34 and 14.36 (Section 12).
At the cap of the two ends of a ribbon the runs pair up and the entering run of every pair takes the member of the
other (`capSubst`). A substitution of frames is an evaluation at other values of the frames (`capSubst_eval`), so a
capped state in order stays in order once the paired runs agree or carry a read entry (`stateOK_capNodeW`): the
carried slots of a read entry and of the entry it repeats give the two runs of a read pair one slot. The oracle of the
capped state fits whether or not they agree, from the fit of the state and the letters of the runs
(`fitOK_capNodeW`).

Through a reading of the members (Lemma 14.24) the cancellation of a read pair is stated
at the four reads that occur (`ReadPairCancel`, `CapCancelR`): the carried letter at its carried lift under `m`, the
new entry at its carried lift under `m a⁻¹ b`, the entering run `a` at its running lift and the leaving run `b` at
the lift after the letter. The runs of the two ends of a ribbon read their lifts in mirror
(`MemberReading.runLift_flip`). Under these the cap keeps the invariant and the fit (`stateOK_capNodeWR`,
`fitOK_capNodeWR`); for one datum the cancellation holds (`capCancelR_deco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A pair substitution evaluates as the original at some frames. -/
theorem pairSubst_eval {G : Type} [Group G] (leaf fr : ℕ → G) (a b : AccTerm) :
    ∃ fr' : ℕ → G, ∀ c, (pairSubst a b c).eval leaf fr = c.eval leaf fr' := by
  unfold pairSubst
  rcases frameOf a with _ | ⟨P, j⟩
  · exact ⟨fr, fun _ => rfl⟩
  · exact ⟨_, AccTerm.eval_subst leaf fr _ _⟩

/-- Cap substitution of no pairs is the identity. -/
theorem capSubst_nil : capSubst [] = id := by rw [capSubst]

/-- Cap substitution of pairs headed by `(a, b)` substitutes `(a, b)` first. -/
theorem capSubst_cons (a b : AccTerm) (rest : List (AccTerm × AccTerm)) :
    capSubst ((a, b) :: rest) =
      capSubst (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)) ∘ pairSubst a b := by
  rw [capSubst]

/-- **A substitution of frames is an evaluation at other values of the frames.** -/
theorem capSubst_eval {G : Type} [Group G] (leaf : ℕ → G) :
    ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n → ∀ fr : ℕ → G,
      ∃ fr' : ℕ → G, ∀ c, (capSubst ps c).eval leaf fr = c.eval leaf fr'
  | _, [], _, fr => ⟨fr, fun _ => by rw [capSubst_nil]; rfl⟩
  | 0, _ :: _, h, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, h, fr => by
      obtain ⟨fr1, h1⟩ := capSubst_eval leaf n
        (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)) (by simp at h ⊢; omega) fr
      obtain ⟨fr2, h2⟩ := pairSubst_eval leaf fr1 a b
      refine ⟨fr2, fun c => ?_⟩
      rw [capSubst_cons, Function.comp_apply, h1, h2]

/-- Looking up in a table with mapped values maps the lookup. -/
theorem lookup_map_snd {β γ : Type} (g : β → γ) (k : ℕ) :
    ∀ ts : List (ℕ × β), (ts.map fun t => (t.1, g t.2)).lookup k = (ts.lookup k).map g
  | [] => rfl
  | t :: ts => by
      by_cases h : k = t.1
      · subst h; simp [List.lookup]
      · have hb : (k == t.1) = false := beq_false_of_ne h
        simp only [List.map_cons, List.lookup, hb]
        exact lookup_map_snd g k ts

section CapKeys

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  {n : ℕ} {S : CouponSignature n}

/-- The substitution of a cap. -/
def capF (p' : ℕ × Bool) (x : NodeWG S R) : AccTerm → AccTerm :=
  capSubst (capPairs ent p' x)

/-- The oracle of a capped node at an inner word is the substituted oracle of the node. -/
theorem nodeO_cap_lt {G : Type} [Group G] (leaf fr fr' : ℕ → G) (p' : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeWG S R)
    (hfr : ∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr') {k : ℕ} (hk : k < wordCount x.1) :
    nodeO leaf fr (capNodeW segs e0 addr ent p' row x) k = nodeO leaf fr' x k := by
  have hb : (k == wordCount x.1) = false := beq_false_of_ne (by omega)
  simp only [nodeO, capNodeW, substW, List.lookup_append, lookup_map_snd, List.lookup, hb, Option.or_none]
  cases x.2.2.1.lookup k with
  | none => rfl
  | some σ =>
      simp only [Option.map_some, Option.getD_some, decoSel_map_map]
      congr 1
      funext c
      exact hfr c

/-- The oracle of a capped node at the new word is the run pair of the cap. -/
theorem nodeO_cap_wc {G : Type} [Group G] (leaf fr fr' : ℕ → G) (p' : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeWG S R)
    (hfr : ∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr') (hx : KeysOK x) :
    nodeO leaf fr (capNodeW segs e0 addr ent p' row x) (wordCount x.1) =
      (DecoSel.cat (runSel segs (p'.1, !p'.2) (x.2.1.headD [])) (runSel segs p' ((x.2.1.drop 1).headD []))).map
        (AccTerm.eval leaf fr') := by
  simp only [nodeO, capNodeW, substW, List.lookup_append, lookup_map_snd,
    lookup_eq_none_of_keys hx.2 le_rfl, Option.map_none, Option.none_or, List.lookup, beq_self_eq_true,
    Option.getD_some, decoSel_map_map]
  congr 1
  funext c
  exact hfr c

/-- The oracle of a capped node beyond its words is empty. -/
theorem nodeO_cap_high {G : Type} [Group G] (leaf fr : ℕ → G) (p' : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeWG S R)
    (hx : KeysOK x) {k : ℕ} (hk : wordCount x.1 < k) :
    nodeO leaf fr (capNodeW segs e0 addr ent p' row x) k = .lit [] := by
  have hb : (k == wordCount x.1) = false := beq_false_of_ne (by omega)
  simp only [nodeO, capNodeW, substW, List.lookup_append, lookup_map_snd,
    lookup_eq_none_of_keys hx.2 (by omega : wordCount x.1 ≤ k), Option.map_none, Option.none_or, List.lookup, hb]
  rfl

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (P : DecoProgram) (D : DecoReading R)

end CapKeys

section CapStep

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  {Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop}
  {Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop}

/-- Capping keeps the number of variables. -/
theorem nVars_capNode (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R.signature) :
    nVars (capNode e0 addr p' row c) = nVars c := by
  simp only [capNode, nVars_comp, nVars_tensor, nVars_cap, nVars_idRow]
  omega

/-! ### The read pairs of a cap -/

/-- Equal values give equal positions. -/
theorem posOf_eq_of_vals {A B : SelWord R} (h : A.map (fun s => (s.2 : ℕ)) = B.map (fun s => (s.2 : ℕ))) :
    R.posOf A = R.posOf B := by
  funext k
  have e := congrArg (·[k]?) h
  simp only [List.getElem?_map] at e
  simp only [RecordDatum.posOf, e]
/-- The two orientations of a word of one letter are that letter and its dual, with the same slot under every
member. -/
theorem decoWordAt_single (hD : ∀ g t, ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2) {i : ℕ}
    (h : P.len i = 1) (b : Bool) :
    ∃ u v, decoWordAt P i b = [u] ∧ decoWordAt P i (!b) = [v] ∧ ∀ g, ((D.selOf g v).2 : ℕ) = (D.selOf g u).2 := by
  obtain ⟨w, hw⟩ : ∃ w, P.word i = [w] := by
    unfold DecoProgram.len at h
    rcases hw : P.word i with _ | ⟨w, _ | ⟨w', l⟩⟩
    · rw [hw] at h; simp at h
    · exact ⟨w, rfl⟩
    · rw [hw] at h; simp at h
  cases b
  · exact ⟨DecoLetter.dual w, w, by simp [decoWordAt, hw], by simp [decoWordAt, hw], fun g => (hD g w).symm⟩
  · exact ⟨w, DecoLetter.dual w, by simp [decoWordAt, hw], by simp [decoWordAt, hw], fun g => hD g w⟩


/-- The run `i` of the flipped port is the run of the port at the mirror index, flipped. -/
theorem portSegsW_pair (q : ℕ × Bool) {i : ℕ} (hi : i < (segs q.1).length) :
    (portSegsW segs (q.1, !q.2)).getD i (0, false) =
      (((portSegsW segs q).getD ((segs q.1).length - 1 - i) (0, false)).1,
        !((portSegsW segs q).getD ((segs q.1).length - 1 - i) (0, false)).2) := by
  obtain ⟨e, b⟩ := q
  dsimp only at hi ⊢
  cases b
  · simp only [portSegsW, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by omega), List.getElem_reverse,
      List.getElem_map]
    simp only [List.length_map]
  · simp only [portSegsW, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse,
      List.getElem_map]
    simp only [List.length_map, Bool.not_not, show (segs e).length - 1 - ((segs e).length - 1 - i) = i by omega]

/-- **The paired runs agree at the cap, or carry a read entry** (Lemma 14.34): at every pair of runs of the
cap of the first two ports of a state, a pair with a read entry is one letter, and the two runs agree after the
substitution at every value of the leaves and of the frames in the group `G`, or the pair has its read entry. -/
def CapReadsG (G : Type) [Group G] {n : ℕ} {S : CouponSignature n} (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
    (ent : ℕ × Bool → List Bool) (p' : ℕ × Bool) (x : NodeWG S R) : Prop :=
  ∀ i < (x.2.1.headD []).length,
    ((readEntry segs ent p' x i).isSome → P.len ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).1 = 1) ∧
    ((∀ leaf fr : ℕ → G, (capF ent p' x ((x.2.1.headD []).getD i .one)).eval leaf fr =
      (capF ent p' x (((x.2.1.drop 1).headD []).reverse.getD i .one)).eval leaf fr) ∨
      (readEntry segs ent p' x i).isSome)

/-- **The paired runs agree at the cap, or carry a read entry**, the agreement in the slot permutations (`CapReadsG`
at `R.Perms`). -/
abbrev CapReads (p' : ℕ × Bool) (x : NodeW R) : Prop := CapReadsG R.Perms P segs ent p' x

end CapStep

/-! ## The cap through a reading of the members -/

section CapSegments

variable {R₀ RT : RecordDatum L}

/-- The segments of the other end of a ribbon are those of a port, reversed and flipped. -/
theorem portSegsW_flip (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) :
    portSegsW segs (q.1, !q.2) = ((portSegsW segs q).map fun s => (s.1, !s.2)).reverse := by
  obtain ⟨e, b⟩ := q
  cases b
  · simp [portSegsW]
  · simp only [portSegsW, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_reverse, List.map_map,
      List.reverse_reverse]
    simp [Function.comp_def]

namespace MemberReading

variable (rd : MemberReading R₀ RT) (P : DecoProgram)

/-- The letters of `R₀` of a segment. -/
def segLettersR (s : ℕ × Bool) : List (Fin R₀.letters) := ((decoWordAt P s.1 s.2).map Prod.fst).map rd.lo

/-- **The lift after a list of segments** read from a lift. -/
def afterSegs (l : rd.Lift) (S : List (ℕ × Bool)) : rd.Lift := rd.after l (S.map (rd.segLettersR P)).flatten

/-- **The running lift of a run of a port**: the lift of the port after the letters of the runs before it. -/
def runLift (pl : ℕ × Bool → rd.Lift) (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) (j : ℕ) : rd.Lift :=
  rd.afterSegs P (pl q) ((portSegsW segs q).take j)

/-- Advancing the lift by concatenated segments advances by the two parts in order. -/
theorem afterSegs_append (l : rd.Lift) (S S' : List (ℕ × Bool)) :
    rd.afterSegs P l (S ++ S') = rd.afterSegs P (rd.afterSegs P l S) S' := by
  simp only [afterSegs, List.map_append, List.flatten_append, after_append]

/-- Advancing the lift by segments headed by `s` advances by `s` first. -/
theorem afterSegs_cons (l : rd.Lift) (s : ℕ × Bool) (S : List (ℕ × Bool)) :
    rd.afterSegs P l (s :: S) = rd.afterSegs P (rd.after l (rd.segLettersR P s)) S := by
  simp only [afterSegs, List.map_cons, List.flatten_cons, after_append]

/-- **A word followed by its dual returns to the lift** (the dual step law). -/
theorem after_word_dual (hS : rd.StepDual) : ∀ (l : rd.Lift) (w : DecoWord),
    rd.after (rd.after l ((w.map Prod.fst).map rd.lo)) (((w.reverse.map DecoLetter.dual).map Prod.fst).map rd.lo) = l
  | _, [] => rfl
  | l, t :: w => by
      have ih := after_word_dual hS (rd.step l (rd.lo t.1)) w
      simp only [List.map_cons, after, List.reverse_cons, List.map_append, List.map_nil, after_append] at ih ⊢
      rw [ih]
      exact hS l t

/-- **A list of segments followed by its flipped reverse returns to the lift.** -/
theorem afterSegs_cancel (hS : rd.StepDual) : ∀ (l : rd.Lift) (S : List (ℕ × Bool)),
    rd.afterSegs P (rd.afterSegs P l S) ((S.map fun s => (s.1, !s.2)).reverse) = l
  | _, [] => rfl
  | l, s :: S => by
      rw [afterSegs_cons, List.map_cons, List.reverse_cons, afterSegs_append,
        afterSegs_cancel hS (rd.after l (rd.segLettersR P s)) S]
      simp only [afterSegs, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        segLettersR, decoWordAt_not]
      exact rd.after_word_dual hS l _

/-- The letters of the runs of a port are the letters of its segments. -/
theorem termLetters_runSel_segs {G : Type} (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) :
    ∀ {S : List (ℕ × Bool)} (ms : List G), S = portSegsW segs q → ms.length = S.length →
      rd.termLetters P (runSel (R := R₀) segs q ms) = (S.map (rd.segLettersR P)).flatten := by
  intro S ms hS hl
  rw [termLetters_runSel, runTags, ← hS]
  clear hS
  induction S generalizing ms with
  | nil => cases ms <;> rfl
  | cons s S ih =>
      cases ms with
      | nil => simp at hl
      | cons m ms =>
          rw [segTags_cons, tagLetters_append, ih ms (by simpa using hl)]
          simp [tagLetters, segLettersR, Function.comp_def]

end MemberReading

end CapSegments

section CapReading

variable {R₀ RT : RecordDatum L}

namespace MemberReading

variable (rd : MemberReading R₀ RT) (P : DecoProgram)

/-- **Members giving every run the same slots at its running lifts give the same slots** to the selected word of a
list of segments read from a lift. -/
theorem slots_catSels_congr : ∀ (S : List (ℕ × Bool)) (l : rd.Lift) (ms ms' : List rd.M),
    ms.length = S.length → ms'.length = S.length →
    (∀ i < S.length, (rd.readWord (rd.afterSegs P l (S.take i)) (ms.getD i 1)
        (decoWordAt P (S.getD i (0, false)).1 (S.getD i (0, false)).2)).map (fun s => (s.2 : ℕ)) =
      (rd.readWord (rd.afterSegs P l (S.take i)) (ms'.getD i 1)
        (decoWordAt P (S.getD i (0, false)).1 (S.getD i (0, false)).2)).map (fun s => (s.2 : ℕ))) →
    (rd.den P l (catSels (List.zipWith (fun s g => DecoSel.ref s.1 g s.2) S ms))).map (fun s => (s.2 : ℕ)) =
      (rd.den P l (catSels (List.zipWith (fun s g => DecoSel.ref s.1 g s.2) S ms'))).map (fun s => (s.2 : ℕ))
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, _, [], _, h, _, _ => by simp at h
  | _ :: _, _, _ :: _, [], _, h, _ => by simp at h
  | s :: S, l, m :: ms, m' :: ms', hl, hl', h => by
      simp only [List.zipWith_cons_cons, catSels, den_cat, List.map_append]
      have h0 := h 0 (by simp)
      simp only [List.take_zero, List.getD_cons_zero] at h0
      have e0 : rd.afterSegs P l [] = l := rfl
      rw [e0] at h0
      have htl := slots_catSels_congr S (rd.after l (rd.termLetters P (DecoSel.ref s.1 m s.2))) ms ms'
        (by simpa using hl) (by simpa using hl') fun i _hi => by
          have := h (i + 1) (by simp; omega)
          simpa only [List.take_succ_cons, afterSegs_cons, List.getD_cons_succ, segLettersR, termLetters] using this
      have et : rd.termLetters P (DecoSel.ref s.1 m' s.2) = rd.termLetters P (DecoSel.ref s.1 m s.2) := rfl
      rw [et, htl]
      exact congrArg (· ++ _) h0

end MemberReading

variable {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (laws : RT.Laws)
  (X : CompressedExpansion RT.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (rd : MemberReading R₀ RT)
  (Adm : CExpr RT.signature → (ℕ → rd.M) → (ℕ → rd.M) → Prop) (wv : CExpr RT.signature → DecoSel R₀ rd.M → SelWord RT)
  (pl : ℕ × Bool → rd.Lift) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  (cl : ℕ × ℕ × Bool → rd.M → rd.Lift)

end CapReading

section CapReadingSteps

variable {R₀ RT : RecordDatum L} {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (laws : RT.Laws) (X : CompressedExpansion RT.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (rd : MemberReading R₀ RT)
  (Adm : CExpr RT.signature → (ℕ → rd.M) → (ℕ → rd.M) → Prop) (wv : CExpr RT.signature → DecoSel R₀ rd.M → SelWord RT)
  (pl : ℕ × Bool → rd.Lift) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  (cl : ℕ × ℕ × Bool → rd.M → rd.Lift)

variable {X ws P rd Adm wv pl segs addr}

variable {Rd : (ℕ → rd.M) → CExpr RT.signature → List (Fin d) → Prop}
  {Cr : CExpr RT.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → rd.M → Prop}

end CapReadingSteps

section CapReadingStep

variable {R₀ RT : RecordDatum L} {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (laws : RT.Laws) (X : CompressedExpansion RT.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool) (isStrip : ℕ → Bool) {P : DecoProgram} {rd : MemberReading R₀ RT}
  {Adm : CExpr RT.signature → (ℕ → rd.M) → (ℕ → rd.M) → Prop} {wv : CExpr RT.signature → DecoSel R₀ rd.M → SelWord RT}
  {pl : ℕ × Bool → rd.Lift} {segs : ℕ → List (ℕ × Bool)} (e0 : ℕ) {addr : ℕ → ℕ} (ent : ℕ × Bool → List Bool)
  {cl : ℕ × ℕ × Bool → rd.M → rd.Lift}
  {Rd : (ℕ → rd.M) → CExpr RT.signature → List (Fin d) → Prop}
  {Cr : CExpr RT.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → rd.M → Prop}

end CapReadingStep


/-! ## The cap at one datum -/

section CapInstance

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  {Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop}
  {Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop}

end CapInstance

end SymPlGH.Record.Direct
