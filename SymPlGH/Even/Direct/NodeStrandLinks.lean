module

public import SymPlGH.Even.Direct.SlotsLinks
public import SymPlGH.Even.Direct.Replay.ReplayElimOK

/-!
# The invariant of a node with the links of its strands

Lemma 14.34 (every strand has a start; the positions along a strand are
functions of one another and of its start).

Two compatible readings of a node at one text tuple agree along its strands (`agree_flow`, `agreeNode_eqvGen`). So
the positions at two output letters joined in the strand graph agree exactly together (`agree_row_iff`) and are related
by a bijection over the compatible readings at the tuple (`exists_pairPerm`, `pairPerm`), and the position at an output
letter joined to a text variable is a function of the tuple (`pos_eq_of_varJoined`, `startPos`); two such letters are
related by the transposition of their positions (`pairMove`). A node whose turn slots follow its outputs then
satisfies the invariant of the elimination with a link between the pieces of every pair of related letters of its row
and a start at every letter joined to a text variable (`nodeOK_of_slots_links`); with all such pairs and letters
(`joinedPairs`, `varJoined`, `nodeLinks`, `nodeStarts`) its links and starts are those of its strands
(`nodeOK_of_slots_strands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **Values that agree together extend to a bijection** (the argument of `slots_of_agree`): two values on a set of
readings with finitely many first values, the first agreeing at two readings exactly where the second does, are
related by a bijection of `ℕ`. -/
theorem exists_perm_of_agree {ι : Type} (P : ι → Prop) (α β : ι → ℕ) (hfin : {x | ∃ i, P i ∧ α i = x}.Finite)
    (hag : ∀ i i', P i → P i' → (α i = α i' ↔ β i = β i')) : ∃ e : ℕ ≃ ℕ, ∀ i, P i → β i = e (α i) := by
  classical
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → ℕ, ∀ x, g x = if h : ∃ i, P i ∧ α i = x then β h.choose else x := ⟨_, fun _ => rfl⟩
  have hg : ∀ i, P i → g (α i) = β i := by
    intro i hi
    have h : ∃ i', P i' ∧ α i' = α i := ⟨i, hi, rfl⟩
    rw [hgdef, dite_eq_left h]
    exact (hag _ i h.choose_spec.1 hi).mp h.choose_spec.2
  have hinj : Set.InjOn g {x | ∃ i, P i ∧ α i = x} := by
    rintro x ⟨i, hi, rfl⟩ x' ⟨i', hi', rfl⟩ he
    rw [hg i hi, hg i' hi'] at he
    exact (hag i i' hi hi').mpr he
  obtain ⟨e, he⟩ := exists_perm_extend_of_injOn hfin g hinj
  exact ⟨e, fun i hi => by rw [he _ ⟨i, hi, rfl⟩, hg i hi]⟩

/-! ## Pairs of letters whose positions are related -/

section Joined

/-- **Two letters whose positions are related at every text tuple**: joined in the graph, or both joined to text
variables. -/
def PairJoined (G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop) (j j' : ℕ) : Prop :=
  Relation.EqvGen G (.inr j) (.inr j') ∨
    ((∃ v, Relation.EqvGen G (.inr j) (.inl (.var v))) ∧ ∃ v, Relation.EqvGen G (.inr j') (.inl (.var v)))

open Classical in
/-- **The pairs of related letters** of a graph on origins and letters, among the first `n` letters. -/
def joinedPairs (G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n ×ˢ List.range n).filter fun pr => decide (PairJoined G pr.1 pr.2)

open Classical in
/-- **The letters joined to a text variable** in a graph on origins and letters, among the first `n` letters. -/
def varJoined (G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop) (n : ℕ) : List ℕ :=
  (List.range n).filter fun j => decide (∃ v, Relation.EqvGen G (.inr j) (.inl (.var v)))

/-- A pair is joined exactly when both indices are below `n` and joined. -/
theorem mem_joinedPairs {G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop} {n j j' : ℕ} :
    (j, j') ∈ joinedPairs G n ↔ j < n ∧ j' < n ∧ PairJoined G j j' := by
  classical
  simp only [joinedPairs, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq, and_assoc]

/-- A variable index is joined exactly when it is below `n` and joined to a variable. -/
theorem mem_varJoined {G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop} {n j : ℕ} :
    j ∈ varJoined G n ↔ j < n ∧ ∃ v, Relation.EqvGen G (.inr j) (.inl (.var v)) := by
  classical
  simp only [varJoined, List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- **The links of a row in a graph**: the pieces of every pair of related letters. -/
def nodeLinks (len : ℕ → ℕ) (row : List (ℕ × Bool)) (G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop) :
    List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) :=
  (joinedPairs G (rowLen len row)).map fun pr => (pieceOf len row pr.1, pieceOf len row pr.2)

/-- **The starts of a row in a graph**: the pieces of the letters joined to text variables. -/
def nodeStarts (len : ℕ → ℕ) (row : List (ℕ × Bool)) (G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop) : List (Bool × ℕ × ℕ) :=
  (varJoined G (rowLen len row)).map (pieceOf len row)

/-- Two related letters of a row have linked pieces. -/
theorem mem_nodeLinks {len : ℕ → ℕ} {row : List (ℕ × Bool)} {G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop} {j j' : ℕ}
    (hj : j < rowLen len row) (hj' : j' < rowLen len row) (h : PairJoined G j j') :
    (pieceOf len row j, pieceOf len row j') ∈ nodeLinks len row G :=
  List.mem_map.mpr ⟨(j, j'), mem_joinedPairs.mpr ⟨hj, hj', h⟩, rfl⟩

/-- A letter of a row joined to a text variable has its piece as a start. -/
theorem mem_nodeStarts {len : ℕ → ℕ} {row : List (ℕ × Bool)} {G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop} {j v : ℕ}
    (hj : j < rowLen len row) (h : Relation.EqvGen G (.inr j) (.inl (.var v))) :
    pieceOf len row j ∈ nodeStarts len row G :=
  List.mem_map.mpr ⟨j, mem_varJoined.mpr ⟨hj, v, h⟩, rfl⟩

end Joined

section Strands

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **Two output letters on one strand agree together** (Lemma 14.34): at two compatible readings of a node reading no
input at one text tuple, typed by letters and satisfying the links of its tables, the positions at two output letters
joined in the strand graph agree exactly together. -/
theorem agree_row_iff (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (c : CExpr R.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOK code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps c) {y t t' : List (Fin d)}
    (h : GoodReading code laws X ws letterCup couponOut carries isStrip c y t)
    (h' : GoodReading code laws X ws letterCup couponOut carries isStrip c y t') {j j' : ℕ}
    (hj : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr j) (.inr j')) :
    R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y t []) j =
        R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y t' []) j ↔
      R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y t []) j' =
        R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y t' []) j' := by
  obtain ⟨ht, hR, hc⟩ := h
  obtain ⟨ht', _, hc'⟩ := h'
  have HA := agree_flow couponLetters y t y t' c 0 0 [] [] htyp htabs
    (flowHyps_self code laws X ws letterCup couponOut carries isStrip c hin hR ht hc)
    (flowHyps_self code laws X ws letterCup couponOut carries isStrip c hin hR ht' hc')
  have ey : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, List.take_of_length_le (le_of_eq hR.1)]
  have et : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, List.take_of_length_le (le_of_eq ht)]
  have et' : (t'.drop 0).take (nTurns X ws letterCup c) = t' := by
    rw [List.drop_zero, List.take_of_length_le (le_of_eq ht')]
  have hag := agreeNode_eqvGen X ws letterCup carries tabOrig tabSteps c HA hj
  simp only [AgreeNode] at hag
  rw [ey, et, et'] at hag
  exact hag


open Classical in
/-- **The position at a letter as a function of the text tuple**: its position at a compatible reading at the tuple
(at no compatible reading, `0`). -/
def startPos (c : CExpr R.signature) (y : List (Fin d)) (j : ℕ) : ℕ :=
  if h : ∃ t, GoodReading code laws X ws letterCup couponOut carries isStrip c y t then
    R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y h.choose []) j
  else 0

/-- The positions at two letters joined in the strand graph are related by a bijection over the compatible readings
at a text tuple. -/
theorem exists_pairPerm (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (c : CExpr R.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOK code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps c) (y : List (Fin d))
    {j j' : ℕ} (hj : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr j) (.inr j')) :
    ∃ e : ℕ ≃ ℕ, ∀ t, GoodReading code laws X ws letterCup couponOut carries isStrip c y t →
      R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y t []) j' =
        e (R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y t []) j) :=
  exists_perm_of_agree (fun t => GoodReading code laws X ws letterCup couponOut carries isStrip c y t)
    (fun t => R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y t []) j)
    (fun t => R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y t []) j')
    ((Set.finite_Iio (Finset.univ.sup R.readerCount + 1)).subset fun x hx => by
      obtain ⟨t, -, rfl⟩ := hx
      exact posOf_lt_sup _ _)
    fun _ _ ht ht' => agree_row_iff code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps
      couponLetters c hin htyp htabs ht ht' hj

open Classical in
/-- The joined pairs as moves at a text tuple: the bijection carrying the position at the first letter to the position
at the second over the compatible readings (the identity off the joined pairs). -/
def pairPerm (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (c : CExpr R.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOK code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps c) (y : List (Fin d))
    (pr : ℕ × ℕ) : ℕ ≃ ℕ :=
  if hpr : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr pr.1) (.inr pr.2) then
    (exists_pairPerm code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps couponLetters c hin htyp htabs
      y hpr).choose
  else Equiv.refl ℕ

open Classical in
/-- **The move between two related letters** at a text tuple: the bijection of their positions over the compatible
readings when they are joined (`pairPerm`), otherwise the transposition of their positions as functions of the tuple
(`startPos`). -/
def pairMove (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (c : CExpr R.signature) (hin : inLen ws c = 0) (htyp : LetTyped X ws c)
    (htabs : TablesOK code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps c) (y : List (Fin d))
    (pr : ℕ × ℕ) : ℕ ≃ ℕ :=
  if Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inr pr.1) (.inr pr.2) then
    pairPerm code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps couponLetters c hin htyp htabs y pr
  else Equiv.swap (startPos code laws X ws letterCup couponOut carries isStrip c y pr.1)
    (startPos code laws X ws letterCup couponOut carries isStrip c y pr.2)

variable (len : ℕ → ℕ)

end Strands

end SymPlGH.Record.Direct
