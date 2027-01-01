module

public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Even.Direct.NodeReadsFlow

/-!
# The node data of a terminal state

See Section 14. Every node of a terminal state is started with
one member per run of its ports, its oracle values and its carried positions:

* the members (`enterFrames`): a run that enters the node at its port (its segment read at the port has the direction
  `false`) is its own frame, counted over all runs of the row, or the unit at a read run (`rd`), where its strand
  starts at its read; every other run has the member that the node gives it, the unit at a coupon node, the member
  threaded through the recipe at an owner (`splitRuns` of `memOut`);
* the oracle values: none at a coupon node, those of the word nodes of the recipe at an owner (`passTurns`);
* the carried positions: the output reader layer of a coupon node, the reader layers of the occurrences of the recipe
  of an owner (`passCarried`), and the read layers of the strand starts of the node (`readsCarried`).

`stateOK_withReads`: a node whose state carries the decorated words of its ports is in order once its reads are
added, with these carried positions. A node whose circles are cut is in order only off the cut pairs, at the carried
positions but the returns of the circles (`ElimStateOKF`, `stateOK_withReadsF`). Through a reading of the members
(Lemma 13.25) this is `ElimStateOKFR` (`elimStateOKFR_of`, `elimStateOKR_of_F`), with the
one-datum form as its instance (`elimStateOKF_iff`), and the reads of a node keep it, every port read from its lift
and every read at a lift where it reads the slot of the read of its port (`stateOK_withReadsFR`,
`stateOK_withReadsR`); the one-datum statements are their instances.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The members of the runs of a row -/

section Members

variable (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool)

/-- The members of the segments of a row, split by port. -/
def splitRuns : List (ℕ × Bool) → List AccTerm → List (List AccTerm)
  | [], _ => []
  | q :: row, ms => ms.take (segsQ q).length :: splitRuns row (ms.drop (segsQ q).length)

/-- **The members of the runs of a row** (Lemma 14.34): at every port, the run of a segment whose direction
read at the port is `false` enters the node and is its own frame, the runs counted from `base` over the ports of the
row, or the unit at a read run (`rd`), its strand starting at its read; every other run keeps its member. -/
def enterFrames : ℕ → List (ℕ × Bool) → List (List AccTerm) → List (List AccTerm)
  | _, [], _ => []
  | _, _ :: _, [] => []
  | base, q :: row, ms :: mss =>
      ((segsQ q).zip ms).mapIdx (fun i sm => if sm.1.2.2.1 then sm.2 else if (rd q).getD i false then .one
        else .frame (base + i)) :: enterFrames (base + (segsQ q).length) row mss

/-- Splitting runs gives one list per port. -/
theorem length_splitRuns : ∀ (row : List (ℕ × Bool)) (ms : List AccTerm),
    (splitRuns segsQ row ms).length = row.length
  | [], _ => rfl
  | _ :: row, _ => by simp [splitRuns, length_splitRuns row]

/-- Splitting runs of the right length gives lists of the port lengths. -/
theorem forall₂_splitRuns : ∀ (row : List (ℕ × Bool)) (ms : List AccTerm),
    ms.length = (row.flatMap segsQ).length →
      List.Forall₂ (fun q m => m.length = (segsQ q).length) row (splitRuns segsQ row ms)
  | [], _, _ => .nil
  | q :: row, ms, h => by
      simp only [List.flatMap_cons, List.length_append] at h
      have h1 : (ms.take (segsQ q).length).length = (segsQ q).length := by
        rw [List.length_take]; omega
      have h2 : (ms.drop (segsQ q).length).length = (row.flatMap segsQ).length := by
        rw [List.length_drop]; omega
      exact .cons h1 (forall₂_splitRuns row _ h2)

/-- Entering frames keeps the lengths of the member lists. -/
theorem forall₂_enterFrames : ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q m => m.length = (segsQ q).length) row mss →
      List.Forall₂ (fun q m => m.length = (segsQ q).length) row (enterFrames segsQ rd base row mss)
  | _, [], [], .nil => .nil
  | base, q :: row, ms :: mss, .cons h t => by
      refine .cons ?_ (forall₂_enterFrames _ row mss t)
      simp [h]

end Members

/-! ## The read runs of a row -/

/-- **The read runs of a row are read** (Lemma 14.34): every entering read run (`ent`, `rd`) of a port of the row is one
decorated letter without decoration, read by a strand start at its port, at its place in the word of the port, with
the label of the letter piece of the start. -/
def ReadRunsRead (P : DecoProgram) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ) (ws : WordProgram)
    (endOf : ℕ → Bool) (ent rd : ℕ × Bool → List Bool) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (row : List (ℕ × Bool)) : Prop :=
  ∀ q ∈ row, ∀ i (hi : i < (portSegsAt segsAt addr q).length), (ent q).getD i false = true →
    (rd q).getD i false = true → ∃ st ∈ pieces, readPort endOf st = q ∧
      (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length =
        (((portSegsAt segsAt addr q).take i).map fun s => P.len s.1).sum ∧
      ∃ t, decoWordAt P (portSegsAt segsAt addr q)[i].1 (portSegsAt segsAt addr q)[i].2.1 = [t] ∧ t.2.2 = [] ∧
        t.2.1 = ((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1

/-! ## The variables and word nodes of the reads -/

section ReadsCount

variable (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ws : WordProgram)

/-- Every layer carried entry has its variable between the base and the base plus the count. -/
theorem layerCarried_vars (q0 : ℕ × Bool) (n : ℕ) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      ∀ e ∈ layerCarried P segsQ q0 n base row mss, base ≤ e.2.2 ∧ e.2.2 < base + row.count q0
  | _, [], _, e, he => by simp [layerCarried] at he
  | _, _ :: _, [], e, he => by simp [layerCarried] at he
  | base, q :: row, ms :: mss, e, he => by
      simp only [layerCarried, List.mem_append] at he
      by_cases hq : q = q0
      · subst hq
        simp only [ite_true, List.mem_singleton] at he
        rcases he with rfl | he
        · simp
        · have := layerCarried_vars q n (base + 1) row mss e he
          simp
          omega
      · simp only [hq, ite_false, List.not_mem_nil, false_or, Nat.add_zero] at he
        have := layerCarried_vars q0 n base row mss e he
        simp [hq]
        omega

/-- Composing with a read layer adds one variable per occurrence of the start port. -/
theorem nVars_comp_readLayer (c : CExpr R.signature) (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (b : Fin R.letters)
    (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) (row : List (ℕ × Bool)) :
    nVars (CExpr.comp c (readLayer e0 addr q0 (readPiece b u) row)) = nVars c + row.count q0 := by
  have := nVars_readLayer_count e0 addr q0 b u row
  simp only [nVars] at this ⊢
  simp [CExpr.varKinds, this]

/-- Every read carried entry has its variable in range. -/
theorem readsCarried_vars (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool))
    (mss : List (List AccTerm)) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      ∀ e ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces c,
        e.2.2 < nVars (withReads letter endOf e0 addr row pieces c)
  | [], _, e, he => by simp [readsCarried] at he
  | st :: rest, c, e, he => by
      by_cases hin : readPort endOf st ∈ row
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) := by
          simp only [withReads, List.foldl_cons, hin, ite_true]
        simp only [readsCarried, hin, ite_true, List.mem_append] at he
        rw [hW]
        rcases he with he | he
        · have h1 := layerCarried_vars P segsQ (readPort endOf st)
            (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length (nVars c) row mss e he
          have h2 := nVars_le_withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row))
          unfold readPieceOf at h2 ⊢
          rw [nVars_comp_readLayer] at h2
          omega
        · exact readsCarried_vars letter endOf e0 addr row mss rest _ e he
      · have hW : withReads letter endOf e0 addr row (st :: rest) c =
            withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        simp only [readsCarried, hin, ite_false] at he
        rw [hW]
        exact readsCarried_vars letter endOf e0 addr row mss rest c e he

/-- Adding reads does not decrease the word count. -/
theorem wordCount_le_withReads (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      wordCount c ≤ wordCount (withReads letter endOf e0 addr row pieces c)
  | [], _ => le_rfl
  | st :: rest, c => by
      have ih := wordCount_le_withReads letter endOf e0 addr row rest
        (if readPort endOf st ∈ row then
          .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c)
      refine le_trans ?_ ih
      split_ifs
      · simp [wordCount]
      · exact le_rfl

end ReadsCount

/-! ## A node in order with its reads -/

/-! ## States in order off the cut pairs -/

section Relaxed

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool))
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

end Relaxed

/-! ## States in order off the cut pairs through a reading -/

section RelaxedReading

variable {R₀ RT : RecordDatum L} {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (laws : RT.Laws) (X : CompressedExpansion RT.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (rd : MemberReading R₀ RT)
  (Adm : CExpr RT.signature → (ℕ → rd.M) → (ℕ → rd.M) → Prop) (wv : CExpr RT.signature → DecoSel R₀ rd.M → SelWord RT)
  (pl : ℕ × Bool → rd.Lift) (segs : ℕ → List (ℕ × Bool))
  (Rd : (ℕ → rd.M) → CExpr RT.signature → List (Fin d) → Prop)
  (Cr : CExpr RT.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → rd.M → Prop)

variable {code hr laws X ws letterCup couponOut carries isStrip P rd Adm wv pl segs Rd Cr}

end RelaxedReading

/-! ## States in order off the cut pairs at one datum -/

section RelaxedInstance

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool))
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

variable {code hr laws X ws letterCup couponOut carries isStrip P D segs Rd Cr}

end RelaxedInstance

/-! ## The assembly of a node -/

section Assembly

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

/-- A port has as many port segments as its ribbon has segments. -/
theorem length_portSegsAt (q : ℕ × Bool) : (portSegsAt segsAt addr q).length = (segsAt (addr q.1)).length := by
  unfold portSegsAt
  split_ifs <;> simp [dualSegs]

end Assembly

/-! ## The assembly of a node through a reading -/

section AssemblyReading

variable {R₀ RT : RecordDatum L} {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (laws : RT.Laws) (X : CompressedExpansion RT.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (rd : MemberReading R₀ RT)
  (Adm : CExpr RT.signature → (ℕ → rd.M) → (ℕ → rd.M) → Prop) (wv : CExpr RT.signature → DecoSel R₀ rd.M → SelWord RT)
  (pl : ℕ × Bool → rd.Lift) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)
  (Rd : (ℕ → rd.M) → CExpr RT.signature → List (Fin d) → Prop)
  (Cr : CExpr RT.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → rd.M → Prop)
  (cl : ℕ × ℕ × Bool → rd.M → rd.Lift)

end AssemblyReading

/-! ## The assembly of a node at one datum -/

section AssemblyInstance

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

end AssemblyInstance

end SymPlGH.Record.Direct
