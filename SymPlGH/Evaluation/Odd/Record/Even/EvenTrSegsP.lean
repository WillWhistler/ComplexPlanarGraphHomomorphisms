module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermRefProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermOpsProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSegs
public import SymPlGH.Evaluation.Odd.Record.TransportDeco

/-!
# The segments of a port word as a program

Lemma 14.37. The segments of a port word without its last letter
(`trSegs`) lie along the path to its last letter: one descent along the program finds them (`trSegsStep`), keeping a
reference for every segment, after one step per node of the path (`trSegs_iterate`). As a program the descent is a
capped fold with one step per node of the program and one more, and gives the keys of the segments (`trSegsProgram`,
`trSegsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (DecoProgram DecoNode decoNodeCode decoProgramBits decoNodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run lensOf lensOf_getD)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-! ## The descent -/

section Step

variable (C : DCtx R)

/-- **One step of the descent of the segments**: at a concatenation the part not holding the last letter is kept as a
reference (unless the other part is empty) and the descent goes on in the other part, a dual flips the orientation,
a decoration composes into the accumulated member. -/
def trSegsStep (st : RState R) : RState R :=
  if st.1 then st else
  let i := st.2.1; let g := st.2.2.1; let b := st.2.2.2.1; let m := st.2.2.2.2.1; let acc := st.2.2.2.2.2.1
  let fin := st.2.2.2.2.2.2
  match C.1.getD i .empty with
  | .cat l r =>
      if l < i then
        if r < i then
          if b then
            if C.2.1.getD l 0 = 0 then (false, r, g, true, m, acc, fin)
            else (false, l, g, true, m, acc ++ [refTok r g true], fin)
          else
            if C.2.1.getD r 0 = 0 then (false, l, g, false, m, acc, fin)
            else (false, r, g, false, m, acc ++ [refTok l g false], fin)
        else (false, l, g, b, m, acc, fin)
      else if r < i then (false, r, g, b, m, acc, fin) else (true, i, g, b, m, acc, fin)
  | .dual j => if j < i then (false, j, g, !b, m, acc, fin) else (true, i, g, b, m, acc, fin)
  | .deco h j => if j < i then (false, j, g * C.2.2.getD h 1, b, m, acc, fin) else (true, i, g, b, m, acc, fin)
  | _ => (true, i, g, b, m, acc, fin)

/-- A finished state is fixed by the step of the segments. -/
theorem trSegsStep_done (st : RState R) (h : st.1 = true) : trSegsStep C st = st := by
  simp [trSegsStep, h]

variable {C}

/-- A node that is not empty lies in the program. -/
theorem lt_length_of_node {P : DecoProgram} {i : ℕ} (h : P.getD i .empty ≠ .empty) : i < P.length := by
  by_contra hi
  exact h (List.getD_eq_default _ _ (Nat.le_of_not_lt hi))

/-- **The descent of the segments keeps a reference for every segment**, after one step per node of its path. -/
theorem trSegs_iterate (D : DecoReading R) (hC : C.Fits D) :
    ∀ (i : ℕ) (g : R.Perms) (b : Bool) (m : ℕ) (acc fin : List (Tok R)) (k : ℕ), min i C.1.length + 1 ≤ k →
      ((trSegsStep C)^[k] (false, i, g, b, m, acc, fin)).1 = true ∧
        ((trSegsStep C)^[k] (false, i, g, b, m, acc, fin)).2.2.2.2.2.1 =
          acc ++ (trSegs C.1 D i b g).map fun s => refTok s.1 s.2.2 s.2.1 := by
  obtain ⟨P, lens, vals⟩ := C
  obtain ⟨hlens, hvals⟩ := hC
  simp only at hlens hvals
  subst hlens
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b m acc fin k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hL : ∀ j, (lensOf P)[j]?.getD 0 = P.len j := fun j => by
    rw [← List.getD_eq_getElem?_getD]; exact lensOf_getD P j
  -- the end of the path
  have stop : trSegs P D i b g = [] →
      trSegsStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin) = (true, i, g, b, m, acc, fin) →
      ((trSegsStep (P, lensOf P, vals))^[k] (trSegsStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).1 =
          true ∧
        ((trSegsStep (P, lensOf P, vals))^[k]
          (trSegsStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).2.2.2.2.2.1 =
          acc ++ (trSegs P D i b g).map fun s => refTok s.1 s.2.2 s.2.1 := by
    intro he hs
    rw [hs, iterate_done _ (trSegsStep_done _) k (true, i, g, b, m, acc, fin) rfl, he]
    simp
  -- a step to a child, keeping the references
  have child : ∀ (j : ℕ) (g' : R.Perms) (b' : Bool), j < i → i < P.length →
      trSegs P D i b g = trSegs P D j b' g' →
      trSegsStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin) = (false, j, g', b', m, acc, fin) →
      ((trSegsStep (P, lensOf P, vals))^[k] (trSegsStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).1 =
          true ∧
        ((trSegsStep (P, lensOf P, vals))^[k]
          (trSegsStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).2.2.2.2.2.1 =
          acc ++ (trSegs P D i b g).map fun s => refTok s.1 s.2.2 s.2.1 := by
    intro j g' b' hj hi he hs
    rw [hs, he]
    exact ih j hj g' b' m acc fin k (by simp at hk ⊢; omega)
  -- a step to a child after keeping a reference
  have keep : ∀ (j x : ℕ) (b' : Bool), j < i → i < P.length →
      trSegs P D i b g = (x, b', g) :: trSegs P D j b' g →
      trSegsStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin) =
        (false, j, g, b', m, acc ++ [refTok x g b'], fin) →
      ((trSegsStep (P, lensOf P, vals))^[k] (trSegsStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).1 =
          true ∧
        ((trSegsStep (P, lensOf P, vals))^[k]
          (trSegsStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).2.2.2.2.2.1 =
          acc ++ (trSegs P D i b g).map fun s => refTok s.1 s.2.2 s.2.1 := by
    intro j x b' hj hi he hs
    rw [hs, he]
    obtain ⟨h1, h2⟩ := ih j hj g b' m (acc ++ [refTok x g b']) fin k (by simp at hk ⊢; omega)
    exact ⟨h1, by rw [h2]; simp⟩
  have hnode : P.getD i .empty = P.node i := rfl
  generalize hn : P.node i = nd at hnode
  have hi : nd ≠ .empty → i < P.length := fun h => lt_length_of_node (by rw [hnode]; exact h)
  rw [List.getD_eq_getElem?_getD] at hnode
  cases nd with
  | empty => exact stop (by rw [trSegs, hn]) (by simp [trSegsStep, hnode])
  | letter p => exact stop (by rw [trSegs, hn]) (by simp [trSegsStep, hnode])
  | cat l r =>
      have hi' := hi (by simp)
      by_cases hl : l < i
      · by_cases hr : r < i
        · cases b
          · by_cases h0 : P.len r = 0
            · exact child l g false hl hi' (by rw [trSegs, hn]; simp [hl, hr, h0])
                (by simp [trSegsStep, hnode, hl, hr, hL, h0])
            · exact keep r l false hr hi' (by rw [trSegs, hn]; simp [hl, hr, h0])
                (by simp [trSegsStep, hnode, hl, hr, hL, h0])
          · by_cases h0 : P.len l = 0
            · exact child r g true hr hi' (by rw [trSegs, hn]; simp [hl, hr, h0])
                (by simp [trSegsStep, hnode, hl, hr, hL, h0])
            · exact keep l r true hl hi' (by rw [trSegs, hn]; simp [hl, hr, h0])
                (by simp [trSegsStep, hnode, hl, hr, hL, h0])
        · exact child l g b hl hi' (by rw [trSegs, hn]; simp [hl, hr]) (by simp [trSegsStep, hnode, hl, hr])
      · by_cases hr : r < i
        · exact child r g b hr hi' (by rw [trSegs, hn]; simp [hl, hr]) (by simp [trSegsStep, hnode, hl, hr])
        · exact stop (by rw [trSegs, hn]; simp [hl, hr]) (by simp [trSegsStep, hnode, hl, hr])
  | dual j =>
      by_cases hj : j < i
      · exact child j g (!b) hj (hi (by simp)) (by rw [trSegs, hn]; simp [hj]) (by simp [trSegsStep, hnode, hj])
      · exact stop (by rw [trSegs, hn]; simp [hj]) (by simp [trSegsStep, hnode, hj])
  | deco h j =>
      by_cases hj : j < i
      · exact child j (g * D.decoVal h) b hj (hi (by simp)) (by rw [trSegs, hn]; simp [hj])
          (by simp [trSegsStep, hnode, hj, hvals])
      · exact stop (by rw [trSegs, hn]; simp [hj]) (by simp [trSegsStep, hnode, hj])

end Step

/-! ## The descent as a program -/

section Program

variable (R) in
/-- **One step of the descent of the segments** as a program. -/
def trSegsStepProgram : Program (DIn R) (RState R) (dinBits R) (rstateBits R) :=
  let T : Program (DIn R) Bool (dinBits R) BB := constant _ BB true
  let F : Program (DIn R) Bool (dinBits R) BB := constant _ BB false
  let stop := mkSt T dI dG dB dM dAcc dFin
  let catT := ifProgram (isNatProgram (dLen dA1) 0) (mkSt F dA2 dG T dM dAcc dFin)
    (mkSt F dA1 dG T dM (appP dAcc (singleProgram (refTokProgram dA2 dG T))) dFin)
  let catF := ifProgram (isNatProgram (dLen dA2) 0) (mkSt F dA1 dG F dM dAcc dFin)
    (mkSt F dA2 dG F dM (appP dAcc (singleProgram (refTokProgram dA1 dG F))) dFin)
  let eCat := ifProgram (ltP dA1 dI) (ifProgram (ltP dA2 dI) (ifProgram dB catT catF) (mkSt F dA1 dG dB dM dAcc dFin))
    (ifProgram (ltP dA2 dI) (mkSt F dA2 dG dB dM dAcc dFin) stop)
  let eDual := ifProgram (ltP dA1 dI) (mkSt F dA1 dG (notP dB) dM dAcc dFin) stop
  let eDeco := ifProgram (ltP dA2 dI) (mkSt F dA2 (mulP dG (getDP dA1 dVals 1)) dB dM dAcc dFin) stop
  let node := ifProgram (isNatProgram dTag 2) eCat (ifProgram (isNatProgram dTag 3) eDual (ifProgram (isNatProgram dTag 4) eDeco stop))
  ifProgram dDone (projectSecond (dctxBits R) (rstateBits R)) node

/-- The step program of the segments computes the step. -/
theorem trSegsStepProgram_run (C : DCtx R) (st : RState R) : (trSegsStepProgram R).run (C, st) = trSegsStep C st := by
  obtain ⟨P, lens, vals⟩ := C
  obtain ⟨dn, i, g, b, m, acc, fin⟩ := st
  cases dn
  · simp only [trSegsStepProgram, ifProgram_run, dDone_run, mkSt_run, trSegsStep, List.getD_eq_getElem?_getD, dTag_run,
      isNatProgram_run]
    rcases hn : P[i]?.getD .empty with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨h, j⟩ <;>
      simp [hn, decoNodeCode, List.getD_eq_getElem?_getD]
  · simp [trSegsStepProgram, trSegsStep]

/-- **The descent of the segments keeps the invariant of the descents.** -/
theorem trSegsStep_ok (C : DCtx R) {M m₀ k : ℕ} (hM : decoProgramBits.size C.1 ≤ M) (st : RState R)
    (h : RStateOK M m₀ k st) : RStateOK M m₀ (k + 1) (trSegsStep C st) := by
  obtain ⟨P, lens, vals⟩ := C
  obtain ⟨dn, i, g, b, m, acc, fin⟩ := st
  obtain ⟨hi, hm, ha, hat, hft, hf⟩ := h
  simp only at hi hm ha hat hft hf
  obtain ⟨nc, nd, ne⟩ := node_fields (i := i) hM
  have hkeep : ∀ {x : ℕ} (g' : R.Perms) (b' : Bool), natBitEncoding.size x ≤ M →
      ∀ t ∈ acc ++ [refTok x g' b'], SmallTok M t := by
    intro x g' b' hx t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hat t ht
    · exact smallTok_refTok _ _ hx
  cases dn
  · simp only [trSegsStep, Bool.false_eq_true, ↓reduceIte]
    rcases hn : P.getD i .empty with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨hh, j⟩
    · exact rStateOK_mk hi hm (by len_tac) hat hft hf
    · exact rStateOK_mk hi hm (by len_tac) hat hft hf
    · obtain ⟨hl, hr⟩ := nc l r hn
      simp only
      split_ifs
      all_goals first
        | exact rStateOK_mk hl hm (by len_tac) hat hft hf
        | exact rStateOK_mk hr hm (by len_tac) hat hft hf
        | exact rStateOK_mk hi hm (by len_tac) hat hft hf
        | exact rStateOK_mk hl hm (by len_tac) (hkeep _ _ hr) hft hf
        | exact rStateOK_mk hr hm (by len_tac) (hkeep _ _ hl) hft hf
    · have hj := nd j hn
      simp only
      split_ifs
      · exact rStateOK_mk hj hm (by len_tac) hat hft hf
      · exact rStateOK_mk hi hm (by len_tac) hat hft hf
    · have hj := (ne hh j hn).2
      simp only
      split_ifs
      · exact rStateOK_mk hj hm (by len_tac) hat hft hf
      · exact rStateOK_mk hi hm (by len_tac) hat hft hf
  · simp only [trSegsStep, ↓reduceIte]
    exact rStateOK_mk hi hm (by len_tac) hat hft hf

/-- The kept references of a state of a descent, as a program. -/
def accOutProgram : Program (RState R) (List (Tok R)) (rstateBits R) (termBits R) :=
  (projectFirst (termBits R) _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
    ((projectSecond permsBits _).comp ((projectSecond NB _).comp (projectSecond BB _)))))

/-- The output program returns the kept tokens of the state. -/
@[simp] theorem accOutProgram_run (st : RState R) : (accOutProgram (R := R)).run st = st.2.2.2.2.2.1 := rfl

/-- The key of the segment of a reference token: its node, orientation and member. -/
def segKeyOfTokProgram : Program (Tok R) (ℕ × Bool × R.Perms) (tokBits R) (segKeyBits R) :=
  (tokNode (Program.identity (tokBits R))).fanout ((tokOrient (Program.identity (tokBits R))).fanout
    (tokMember (Program.identity (tokBits R))))

/-- The segment key of a token is its node, orientation and member label. -/
@[simp] theorem segKeyOfTokProgram_run (t : Tok R) : (segKeyOfTokProgram (R := R)).run t = (t.2.2.1, t.2.2.2.2, t.2.2.2.1) := rfl

/-- **The segments of a port word as a program**: the keys of the references kept by the descent from its node. -/
def trSegsProgram : Program (DQ R) (List (ℕ × Bool × R.Perms)) (dqBits R) (listBitEncoding (segKeyBits R)) :=
  (mapFramedList segKeyOfTokProgram).comp (accOutProgram.comp (descentProgram (trSegsStepProgram R)))

/-- **The program of the segments gives the segments** of the port word at a node, orientation and member. -/
theorem trSegsProgram_run (D : DecoReading R) (C : DCtx R) (hC : C.Fits D) (i : ℕ) (g : R.Perms) (b : Bool) (m : ℕ) :
    (trSegsProgram (R := R)).run (C, (i, g, b, m)) = trSegs C.1 D i b g := by
  simp only [trSegsProgram, Program.comp_run, mapFramedList_run]
  rw [descentProgram_run (F := trSegsStep) (fun C st => trSegsStepProgram_run C st)
    (fun C _ _ _ hM st h => trSegsStep_ok C hM st h), accOutProgram_run,
    (trSegs_iterate D hC i g b m [] [] (C.1.length + 1) (by omega)).2]
  simp [List.map_map, Function.comp_def, refTok]

end Program

end SymPlGH.Evaluation.Odd.Record.EvenProg
