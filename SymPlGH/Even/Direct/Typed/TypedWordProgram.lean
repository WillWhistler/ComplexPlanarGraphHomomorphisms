module

public import SymPlGH.Even.Direct.WordProgramNodes
public import SymPlGH.Even.Direct.Compile.CompileWordCaps
public import SymPlGH.Evaluation.Odd.Record.TypeLift

/-!
# The typed word program

Lemma 13.25 (the letters of the typed datum are the pairs `(x, λ)`, every letter of a word at its
own left lift); Lemma 14.23 (words are addresses of the word program
and are reused) and Lemma 14.37 (along a reused word each result is stored by word node, orientation, finite local
data and accumulated permutation).

A letter typing `tl` gives every letter at every left lift a letter of the typed alphabet, whose datum letter is the
typed letter of its datum letter (`map_typedWordAt`). The typed word of a word read from a left lift has every letter
at its own left lift (`typedWordAt`); the typed word of a concatenation is the two typed words side by side
(`typedWordAt_append`), and the typed word of a genuine dual is the dual of the typed word (`dualWord_typedWordAt`).

The typed word program of a word program (`typedProgram`) is one empty node, then the typed copy of every node at
every left lift (`typedNode`, at the address `typedAddr`): a letter is typed at the lift, a concatenation reads its
second part at the lift after the first, a dual reads its word at the lift before it, and a reference to an address not
before the node reads the empty node. It carries the typed word of every node (`word_typedProgram`) and of every port
(`portWordAt_typedPort`), with `1 + |ws| |H|` nodes (`length_typedProgram`).

For the route the typing is the typed letter of the canonical letter (`routeTypedLetter`): its datum letter is the
datum letter of the lifted letters (`lo_routeTypedLetter`), the permutation of a dual letter is the inverse
(`routeLifted_σ_lo_dual`), and the typing commutes with duals (`routeTypedLetter_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Typed words -/

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (lo : Letter → Fin n) (tl : Letter → H → Letter)

/-- **The typed word of a word read from a left lift** (Lemma 13.25): every letter typed at its own left lift. -/
def typedWordAt : Word → H → Word
  | [], _ => []
  | x :: w, l => tl x l :: typedWordAt w (T.σ (lo x) * l)

/-- The typed word of the empty word is empty. -/
@[simp] theorem typedWordAt_nil (l : H) : typedWordAt T lo tl [] l = [] := rfl

/-- The typed word of a cons, with the lift moved by the head letter. -/
theorem typedWordAt_cons (x : Letter) (w : Word) (l : H) :
    typedWordAt T lo tl (x :: w) l = tl x l :: typedWordAt T lo tl w (T.σ (lo x) * l) := rfl

/-- The typed word has the length of the word. -/
theorem length_typedWordAt : ∀ (w : Word) (l : H), (typedWordAt T lo tl w l).length = w.length
  | [], _ => rfl
  | _ :: w, _ => by simp [typedWordAt, length_typedWordAt w]

/-- **The typed word of a concatenation is the two typed words side by side**, the second from the lift after the
first. -/
theorem typedWordAt_append : ∀ (u v : Word) (l : H),
    typedWordAt T lo tl (u ++ v) l =
      typedWordAt T lo tl u l ++ typedWordAt T lo tl v (wordPerm T.σ (u.map lo) * l)
  | [], v, l => by simp
  | x :: u, v, l => by
      rw [List.cons_append, typedWordAt_cons, typedWordAt_cons, typedWordAt_append u v, List.cons_append,
        List.map_cons, wordPerm_cons, mul_assoc]

/-- **The datum letters of a typed word are the typed word of its datum letters**, when the datum letter of a typed
letter is the typed letter of its datum letter. -/
theorem map_typedWordAt (lo' : Letter → Fin R.letters) (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x)) :
    ∀ (w : Word) (l : H), (typedWordAt T lo tl w l).map lo' = T.word (w.map lo) l
  | [], _ => rfl
  | x :: w, l => by
      rw [typedWordAt_cons, List.map_cons, map_typedWordAt lo' hlo w, hlo, List.map_cons]
      rfl

variable {T lo tl}

/-- **The permutation of a genuine dual is the inverse**, when the permutation of a dual letter is the inverse. -/
theorem wordPerm_dualWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) :
    ∀ w : Word, wordPerm T.σ ((WordNode.dualWord w).map lo) = (wordPerm T.σ (w.map lo))⁻¹
  | [] => by simp [WordNode.dualWord]
  | x :: w => by
      have hm : T.σ (lo (x.1, !x.2)) = (T.σ (lo x))⁻¹ := hmate x
      rw [dualWord_cons, List.map_append, wordPerm_append, wordPerm_dualWord hmate w]
      simp [hm, mul_inv_rev]

/-- **The typed word of a genuine dual is the dual of the typed word**, read from the lift after the word, when the
typed letter of a dual letter at the lift after the letter is the dual of the typed letter. -/
theorem dualWord_typedWordAt (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) :
    ∀ (w : Word) (l : H), WordNode.dualWord (typedWordAt T lo tl w l) =
      typedWordAt T lo tl (WordNode.dualWord w) (wordPerm T.σ (w.map lo) * l)
  | [], l => by simp [WordNode.dualWord]
  | x :: w, l => by
      rw [typedWordAt_cons, dualWord_cons, dualWord_cons, dualWord_typedWordAt hmate hdual w, typedWordAt_append,
        wordPerm_dualWord hmate, List.map_cons, wordPerm_cons]
      congr 1
      · rw [mul_assoc]
      · rw [typedWordAt_cons, typedWordAt_nil,
          show (wordPerm T.σ (List.map lo w))⁻¹ * (wordPerm T.σ (List.map lo w) * T.σ (lo x) * l) =
            T.σ (lo x) * l by simp [mul_assoc]]
        exact congrArg (fun y => [y]) (hdual x l).symm

end Words

/-! ## The typed word program -/

section Program

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)

/-- The lift of a number (the unit off the numbering). -/
def liftOfIdx (j : ℕ) : H := if h : j < Fintype.card H then (Fintype.equivFin H).symm ⟨j, h⟩ else 1

/-- The lift of the index of a lift is the lift. -/
theorem liftOfIdx_equivFin (l : H) : liftOfIdx (H := H) (Fintype.equivFin H l) = l := by
  unfold liftOfIdx
  rw [dite_eq_left (Fintype.equivFin H l).isLt]
  simp

/-- **The address of the typed copy of a node at a left lift**: one empty node first, then the copies of every node
at every lift. -/
def typedAddr (i : ℕ) (l : H) : ℕ := 1 + (i * Fintype.card H + Fintype.equivFin H l)

omit [Group H] in
/-- Typed addresses are positive. -/
theorem typedAddr_pos (i : ℕ) (l : H) : 0 < typedAddr i l := by
  unfold typedAddr
  omega

omit [Group H] in
/-- The typed copies of an earlier node come before. -/
theorem typedAddr_lt {j i : ℕ} (h : j < i) (l l' : H) : typedAddr j l' < typedAddr i l := by
  unfold typedAddr
  have h1 := (Fintype.equivFin H l').isLt
  have h2 : (j + 1) * Fintype.card H ≤ i * Fintype.card H := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, one_mul] at h2
  omega

/-- The word of an address as the node `i` reads it: the empty word at an address not before `i`. -/
def wordBefore (ws : WordProgram) (i j : ℕ) : Word := if j < i then ws.word j else []

/-- **The typed copy of a node** at a left lift: a letter typed at the lift, a concatenation reading its second part at
the lift after the first, a dual reading its word at the lift before it; a reference to an address not before the
node reads the empty node `0`. -/
def typedNode (ws : WordProgram) (i : ℕ) (l : H) : WordNode ℕ ℕ :=
  match ws.getD i .empty with
  | .empty => .empty
  | .letter a o => .letter (tl (a, o) l).1 (tl (a, o) l).2
  | .cat j k => .cat (if j < i then typedAddr j l else 0)
      (if k < i then typedAddr k (wordPerm T.σ ((wordBefore ws i j).map lo) * l) else 0)
  | .dual j => .dual (if j < i then typedAddr j ((wordPerm T.σ ((ws.word j).map lo))⁻¹ * l) else 0)

/-- **The typed word program** (Lemmas 13.25 and 14.23): the empty node, then the typed copy of every node at every
lift. -/
def typedProgram (ws : WordProgram) : WordProgram :=
  List.ofFn fun a : Fin (1 + ws.length * Fintype.card H) =>
    if a.val = 0 then .empty
    else typedNode T lo tl ws ((a.val - 1) / Fintype.card H) (liftOfIdx ((a.val - 1) % Fintype.card H))

/-- The typed program has `1 + ws.length * |H|` nodes. -/
theorem length_typedProgram (ws : WordProgram) :
    (typedProgram T lo tl ws).length = 1 + ws.length * Fintype.card H := by
  simp [typedProgram]

/-- A typed address of a node of the program lies in the typed program. -/
theorem typedAddr_lt_length {ws : WordProgram} {i : ℕ} (hi : i < ws.length) (l : H) :
    typedAddr i l < (typedProgram T lo tl ws).length := by
  rw [length_typedProgram]
  unfold typedAddr
  have h1 := (Fintype.equivFin H l).isLt
  have h2 : (i + 1) * Fintype.card H ≤ ws.length * Fintype.card H := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at h2
  omega

/-- The node at zero of the typed program is empty. -/
theorem getD_typedProgram_zero (ws : WordProgram) : (typedProgram T lo tl ws).getD 0 .empty = .empty := by
  rw [List.getD_eq_getElem _ _ (by rw [length_typedProgram]; omega)]
  simp [typedProgram]

/-- The node of the typed program at a typed address is the typed node. -/
theorem getD_typedProgram_addr {ws : WordProgram} {i : ℕ} (hi : i < ws.length) (l : H) :
    (typedProgram T lo tl ws).getD (typedAddr i l) .empty = typedNode T lo tl ws i l := by
  rw [List.getD_eq_getElem _ _ (typedAddr_lt_length T lo tl hi l)]
  have hN : 0 < Fintype.card H := Fintype.card_pos
  have he := (Fintype.equivFin H l).isLt
  have hsub : typedAddr i l - 1 = (Fintype.equivFin H l : ℕ) + i * Fintype.card H := by
    unfold typedAddr
    omega
  have hdiv : (typedAddr i l - 1) / Fintype.card H = i := by
    rw [hsub, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt he, zero_add]
  have hmod : (typedAddr i l - 1) % Fintype.card H = Fintype.equivFin H l := by
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  simp only [typedProgram, List.getElem_ofFn]
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp (typedAddr_pos i l)), hdiv, hmod, liftOfIdx_equivFin]

/-- The word at zero of the typed program is empty. -/
theorem word_typedProgram_zero (ws : WordProgram) : (typedProgram T lo tl ws).word 0 = [] := by
  rw [WordProgram.word_node _ (by rw [length_typedProgram]; omega), getD_typedProgram_zero]
  rfl

variable {T lo tl}

/-- **The typed word program carries the typed word of every node at every lift** (Lemmas 13.25 and 14.23). -/
theorem word_typedProgram (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (ws : WordProgram) :
    ∀ (i : ℕ) (l : H), (typedProgram T lo tl ws).word (typedAddr i l) = typedWordAt T lo tl (ws.word i) l := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l
    by_cases hi : i < ws.length
    · have hbefore : ∀ (j : ℕ) (l' : H),
          (if (if j < i then typedAddr j l' else 0) < typedAddr i l then
            (typedProgram T lo tl ws).word (if j < i then typedAddr j l' else 0) else []) =
            typedWordAt T lo tl (wordBefore ws i j) l' := by
        intro j l'
        by_cases hj : j < i
        · rw [ite_eq_left hj, ite_eq_left (typedAddr_lt hj l l'), ih j hj l', wordBefore, ite_eq_left hj]
        · rw [ite_eq_right hj, ite_eq_left (typedAddr_pos i l), word_typedProgram_zero, wordBefore,
            ite_eq_right hj]
          rfl
      rw [WordProgram.word_node _ (typedAddr_lt_length T lo tl hi l), getD_typedProgram_addr T lo tl hi,
        WordProgram.word_node ws hi]
      unfold typedNode
      split
      · rename_i h
        rw [h]
        rfl
      · rename_i a o h
        rw [h]
        rfl
      · rename_i j k h
        rw [h]
        change (if (if j < i then typedAddr j l else 0) < typedAddr i l then
            (typedProgram T lo tl ws).word (if j < i then typedAddr j l else 0) else []) ++
          (if (if k < i then typedAddr k (wordPerm T.σ ((wordBefore ws i j).map lo) * l) else 0) <
              typedAddr i l then
            (typedProgram T lo tl ws).word
              (if k < i then typedAddr k (wordPerm T.σ ((wordBefore ws i j).map lo) * l) else 0) else []) =
          typedWordAt T lo tl (wordBefore ws i j ++ wordBefore ws i k) l
        rw [hbefore, hbefore, typedWordAt_append]
      · rename_i j h
        rw [h]
        change WordNode.dualWord (if (if j < i then typedAddr j ((wordPerm T.σ ((ws.word j).map lo))⁻¹ * l) else 0) <
              typedAddr i l then
            (typedProgram T lo tl ws).word
              (if j < i then typedAddr j ((wordPerm T.σ ((ws.word j).map lo))⁻¹ * l) else 0) else []) =
          typedWordAt T lo tl (WordNode.dualWord (wordBefore ws i j)) l
        rw [hbefore]
        by_cases hj : j < i
        · rw [dualWord_typedWordAt hmate hdual, wordBefore, ite_eq_left hj, mul_inv_cancel_left]
        · simp [wordBefore, hj, WordNode.dualWord]
    · rw [WordProgram.word_of_le ws (Nat.le_of_not_lt hi), typedWordAt_nil]
      apply WordProgram.word_of_le
      rw [length_typedProgram]
      unfold typedAddr
      have h2 : ws.length * Fintype.card H ≤ i * Fintype.card H :=
        Nat.mul_le_mul_right _ (Nat.le_of_not_lt hi)
      omega

variable (T lo) in
/-- **The typed port** of a port at a left lift: the typed copy of its node, at the lift before the node for a dual
port. -/
def typedPort (ws : WordProgram) (p : ℕ × Bool) (l : H) : ℕ × Bool :=
  (typedAddr p.1 (if p.2 then (wordPerm T.σ ((ws.word p.1).map lo))⁻¹ * l else l), p.2)

/-- **The typed word program carries the typed word of every port.** -/
theorem portWordAt_typedPort (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (ws : WordProgram) (p : ℕ × Bool)
    (l : H) :
    portWordAt (typedProgram T lo tl ws) (typedPort T lo ws p l) = typedWordAt T lo tl (portWordAt ws p) l := by
  obtain ⟨i, b⟩ := p
  cases b
  · simp only [portWordAt, typedPort, Bool.false_eq_true, ↓reduceIte]
    exact word_typedProgram hmate hdual ws i l
  · simp only [portWordAt, typedPort, ↓reduceIte]
    rw [word_typedProgram hmate hdual ws i, dualWord_typedWordAt hmate hdual, mul_inv_cancel_left]

end Program

/-! ## The typing of the route -/

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation}

/-- **The typed letter of the route** (Lemma 13.25): the typed letter of the canonical letter. -/
def routeTypedLetter (names : List ℕ) (s : Letter → Equiv.Perm V) (x : Letter) (l : Equiv.Perm V) : Letter :=
  typedLetter s (canonLetter names x) l

/-- Canonizing commutes with the dual letter. -/
theorem canonLetter_dualLetter (x : Letter) :
    canonLetter names (dualLetter x) = dualLetter (canonLetter names x) := rfl

variable (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (s : Letter → Equiv.Perm V) (C₀ : EvenDatumCore K' e names dimOf)

/-- **The datum letter of the typed letter of the route is the datum letter of the lifted letters.** -/
theorem lo_routeTypedLetter (x : Letter) (l : Equiv.Perm V) :
    TD.lo (routeTypedLetter names s x l) = (routeLifted TD f conj s).lo l (C₀.lo x) := by
  change TD.lo (typedLetter s (canonLetter names x) l) = TD.lo (typedLetter s (untypedLetter (C₀.lo x)) l)
  rw [untypedLetter_lo_canon C₀ x]

/-- The permutation of the datum letter of a letter is that of its canonical letter. -/
theorem routeLifted_σ_lo_canon (x : Letter) :
    (routeLifted TD f conj s).σ (C₀.lo x) = s (canonLetter names x) := by
  change s (untypedLetter (C₀.lo x)) = _
  rw [untypedLetter_lo_canon C₀ x]

/-- **The permutation of a dual letter is the inverse**, under the mate law. -/
theorem routeLifted_σ_lo_dual (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (x : Letter) :
    (routeLifted TD f conj s).σ (C₀.lo (dualLetter x)) = ((routeLifted TD f conj s).σ (C₀.lo x))⁻¹ := by
  rw [routeLifted_σ_lo_canon, routeLifted_σ_lo_canon, canonLetter_dualLetter]
  exact mate (canonLetter names x)

/-- **The typed letter of a dual letter at the lift after the letter is the dual of the typed letter.** -/
theorem routeTypedLetter_dual (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (x : Letter) (l : Equiv.Perm V) :
    routeTypedLetter names s (dualLetter x) ((routeLifted TD f conj s).σ (C₀.lo x) * l) =
      dualLetter (routeTypedLetter names s x l) := by
  rw [routeLifted_σ_lo_canon]
  unfold routeTypedLetter
  rw [canonLetter_dualLetter, dualLetter_typedLetter s mate]

end Route

end SymPlGH.Record.Direct
