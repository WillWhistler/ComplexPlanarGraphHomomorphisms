module

public import SymPlGH.Even.Direct.Typed.TypedDecoProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenSelMove
public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestBasics
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted
public import SymPlGH.Evaluation.Odd.Record.TypedLines

/-!
# Selected words at the lifts as typed terms

Lemma 14.37, at the typed datum (Lemma 14.34). The evaluator at
the lifts keeps the selected word of an untyped word as a term over the typed decorated word program: references to the
typed copies of the nodes under accumulated members, and explicit words of typed letters (`liftSelTyped`). The untyped
selected word of such a term is its selected word of the typed datum, every typed letter read as its untyped letter at
the same slot (`untypeSel`).

A label moves an untyped selected word at a lift letter by letter, on the sort of the typed letter of every letter at
the lift it arrives at (`LiftedLetters.moveSel`). A term keeps its typed letters at their own lifts, so its move carries
the label to the lift of every reference by the action of the lifts on the slot permutations (Lemma 14.34: the global
slot `λ⁻¹ r` is constant along a strand): a reference whose word starts at the lift `λ`, read by the walk from the lift
`l`, has its member multiplied by `act (λ⁻¹ l) g`, and an explicit word is moved letter by letter at the lifts of the
walk (`moveTyped`, `den_moveTyped`). The lift of a reference is read off its address, the address of the typed copy
of its node at its lift (`refLift`). The labels are not read in the coordinates of one lift: the decorations of the
typed program are nodes of the program, acting on the sorts of the typed letters at every lift, and a member multiplied
in at a reference does not relabel them.

The prefix and the suffix of a term are those of the term over the typed program with the references to empty nodes
dropped (`pruneSel`). Along one path of the typed program the references keep the lifts of their positions
(`liftUniform_refTake_typed`, `liftUniform_refDrop_typed`), so cuts and moves commute as terms
(`pruneSel_take_moveTyped`, `pruneSel_drop_moveTyped`), and two moves compose in `G ⋊ H` (`moveTyped_moveTyped`,
`moveTyped_lift`, `moveTyped_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef noDupRef_take noDupRef_drop)

/-- Two slots of one letter with the same number are equal as selected letters. -/
theorem sigma_fin_val_ext {α : Type} {r : α → ℕ} {a : α} {u v : Fin (r a)} (h : u.val = v.val) :
    (⟨a, u⟩ : Σ a, Fin (r a)) = ⟨a, v⟩ := by
  rw [Fin.ext h]

/-! ## Untyped selected words of typed words -/

section Untype

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x))

/-- **The untyped selected word of a selected word of the typed datum**: every typed letter read as its untyped
letter, at the same slot. -/
def untypeSel (s : SelWord RT) : TSel readers := s.map fun x => ⟨un x.1, finCongr (hun x.1) x.2⟩

/-- The letters of an untyped selection are the mapped letters. -/
theorem letters_untypeSel (s : SelWord RT) : TSel.letters (untypeSel readers un hun s) = s.letters.map un := by
  simp [untypeSel, TSel.letters, SelWord.letters, Function.comp_def]

/-- Untyping commutes with concatenation. -/
theorem untypeSel_append (s s' : SelWord RT) :
    untypeSel readers un hun (s ++ s') = untypeSel readers un hun s ++ untypeSel readers un hun s' := by
  simp [untypeSel]

/-- Untyping commutes with taking a prefix. -/
theorem untypeSel_take (s : SelWord RT) (k : ℕ) :
    untypeSel readers un hun (s.take k) = (untypeSel readers un hun s).take k := by
  simp [untypeSel, List.map_take]

/-- Untyping commutes with dropping a prefix. -/
theorem untypeSel_drop (s : SelWord RT) (k : ℕ) :
    untypeSel readers un hun (s.drop k) = (untypeSel readers un hun s).drop k := by
  simp [untypeSel, List.map_drop]

/-- **An untyped selected word typed at the lift `1`**: every letter typed at the unit lift, at the same slot. -/
def retypeSel (tw : TSel readers) : SelWord RT := tw.map fun t => ⟨T.lo 1 t.1, finCongr (hreaders 1 t.1).symm t.2⟩

/-- Untyping a retyped selection gives it back. -/
theorem untypeSel_retypeSel (hunlo : ∀ l a, un (T.lo l a) = a) (tw : TSel readers) :
    untypeSel readers un hun (retypeSel T readers hreaders tw) = tw := by
  unfold untypeSel retypeSel
  rw [List.map_map]
  conv_rhs => rw [← List.map_id tw]
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨a, i⟩ := t
  exact Sigma.ext (hunlo 1 a) ((Fin.heq_ext_iff (congrArg readers (hunlo 1 a))).mpr rfl)

/-- **The permutation of the untyped word of a selected word of the typed datum.** -/
def selPerm (s : SelWord RT) : H := wordPerm T.σ (s.letters.map un)

/-- The permutation of a concatenation is the product of the permutations in reverse order. -/
theorem selPerm_append (s s' : SelWord RT) : selPerm T un (s ++ s') = selPerm T un s' * selPerm T un s := by
  simp [selPerm, SelWord.letters, wordPerm_append]

/-- The permutation of a selection is the permutation of its untyped letters. -/
theorem selPerm_eq_letters (s : SelWord RT) :
    selPerm T un s = wordPerm T.σ (TSel.letters (untypeSel readers un hun s)) := by
  rw [letters_untypeSel]
  rfl

/-- **A move of an untyped selected word at a lift** splits along a concatenation, the second part moved at the lift
after the first. -/
theorem moveSel_append_lift (h : RT.Perms) : ∀ (tw₁ tw₂ : TSel readers) (l : H),
    T.moveSel readers hreaders h l (tw₁ ++ tw₂) =
      T.moveSel readers hreaders h l tw₁ ++ T.moveSel readers hreaders h (wordPerm T.σ (TSel.letters tw₁) * l) tw₂
  | [], _, l => by simp [LiftedLetters.moveSel]
  | ⟨a, i⟩ :: tw₁, tw₂, l => by
      change _ :: T.moveSel readers hreaders h (T.σ a * l) (tw₁ ++ tw₂) =
        _ :: (T.moveSel readers hreaders h (T.σ a * l) tw₁ ++ _)
      rw [moveSel_append_lift h tw₁ tw₂ (T.σ a * l)]
      simp [TSel.letters, mul_assoc]

/-- **A selected word of the typed datum moved by a label at a lift of its untyped word**: the slot of every letter
moved by `g` on the sort of the typed letter of its untyped letter at the lift it arrives at. -/
def moveLit (g : RT.Perms) : H → SelWord RT → SelWord RT
  | _, [] => []
  | l, x :: rest => ⟨x.1, finCongr (hun x.1).symm (finCongr (hreaders l (un x.1))
      (RT.readerAct g (T.lo l (un x.1)) (finCongr (hreaders l (un x.1)).symm (finCongr (hun x.1) x.2))))⟩ ::
      moveLit g (T.σ (un x.1) * l) rest

/-- **The untyped selected word of a moved word is the moved untyped selected word.** -/
theorem untypeSel_moveLit (g : RT.Perms) : ∀ (l : H) (s : SelWord RT),
    untypeSel readers un hun (moveLit T readers hreaders un hun g l s) =
      T.moveSel readers hreaders g l (untypeSel readers un hun s)
  | _, [] => rfl
  | l, ⟨y, j⟩ :: rest => by
      have ih := untypeSel_moveLit g (T.σ (un y) * l) rest
      change _ :: untypeSel readers un hun (moveLit T readers hreaders un hun g (T.σ (un y) * l) rest) =
        _ :: T.moveSel readers hreaders g (T.σ (un y) * l) (untypeSel readers un hun rest)
      rw [ih]
      congr 1

/-- Moving literals keeps the letters. -/
theorem letters_moveLit (g : RT.Perms) : ∀ (l : H) (s : SelWord RT),
    SelWord.letters (moveLit T readers hreaders un hun g l s) = s.letters
  | _, [] => rfl
  | l, ⟨y, _⟩ :: rest => congrArg (List.cons y) (letters_moveLit g (T.σ (un y) * l) rest)

/-- Moving literals keeps the permutation. -/
theorem selPerm_moveLit (g : RT.Perms) (l : H) (s : SelWord RT) :
    selPerm T un (moveLit T readers hreaders un hun g l s) = selPerm T un s := by
  unfold selPerm
  rw [letters_moveLit]

/-- Moving literals commutes with taking a prefix. -/
theorem moveLit_take (g : RT.Perms) : ∀ (l : H) (s : SelWord RT) (k : ℕ),
    (moveLit T readers hreaders un hun g l s).take k = moveLit T readers hreaders un hun g l (s.take k)
  | _, [], _ => by simp [moveLit]
  | _, _ :: _, 0 => by simp [moveLit]
  | l, ⟨y, j⟩ :: rest, k + 1 => by
      simp only [moveLit, List.take_succ_cons]
      rw [moveLit_take g _ rest k]

/-- Moving literals commutes with dropping a prefix, with the lift advanced by the prefix. -/
theorem moveLit_drop (g : RT.Perms) : ∀ (l : H) (s : SelWord RT) (k : ℕ),
    (moveLit T readers hreaders un hun g l s).drop k =
      moveLit T readers hreaders un hun g (selPerm T un (s.take k) * l) (s.drop k)
  | _, [], _ => by simp [moveLit]
  | l, _ :: _, 0 => by simp [selPerm]
  | l, ⟨y, j⟩ :: rest, k + 1 => by
      simp only [moveLit, List.drop_succ_cons, List.take_succ_cons]
      rw [moveLit_drop g _ rest k]
      congr 1
      simp [selPerm, SelWord.letters, mul_assoc]

/-- **Two moves of a word at one lift are the move by the product.** -/
theorem moveLit_moveLit (a b : RT.Perms) : ∀ (l : H) (s : SelWord RT),
    moveLit T readers hreaders un hun a l (moveLit T readers hreaders un hun b l s) =
      moveLit T readers hreaders un hun (a * b) l s
  | _, [] => rfl
  | l, ⟨y, j⟩ :: rest => by
      have ih := moveLit_moveLit a b (T.σ (un y) * l) rest
      change _ :: moveLit T readers hreaders un hun a (T.σ (un y) * l)
          (moveLit T readers hreaders un hun b (T.σ (un y) * l) rest) =
        _ :: moveLit T readers hreaders un hun (a * b) (T.σ (un y) * l) rest
      rw [ih]
      congr 1
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      simp only [finCongr_apply, Fin.val_cast, Fin.cast_cast, Fin.cast_refl, id_eq, RecordDatum.readerAct_mul]

/-- Moving literals by the identity leaves them unchanged. -/
theorem moveLit_one : ∀ (l : H) (s : SelWord RT), moveLit T readers hreaders un hun 1 l s = s
  | _, [] => rfl
  | l, ⟨y, j⟩ :: rest => by
      have ih := moveLit_one (T.σ (un y) * l) rest
      change _ :: moveLit T readers hreaders un hun 1 (T.σ (un y) * l) rest = _
      rw [ih]
      congr 1
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq, RecordDatum.readerAct_one]

variable (act : H → RT.Perms → RT.Perms)

/-- **A move at one lift is a move at another**, by the label carried by the action of the lift between them, when
the lifts act on the sorts as on the slot permutations. -/
theorem moveLit_lift (hS : T.ActsOnSorts readers hreaders act) (g : RT.Perms) (t : H) :
    ∀ (s : SelWord RT) (l l' : H), l⁻¹ * l' = t →
      moveLit T readers hreaders un hun g l' s = moveLit T readers hreaders un hun (act t g) l s
  | [], _, _, _ => rfl
  | ⟨y, j⟩ :: rest, l, l', hll => by
      have ih := moveLit_lift hS g t rest (T.σ (un y) * l) (T.σ (un y) * l')
        (by rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, hll])
      change _ :: moveLit T readers hreaders un hun g (T.σ (un y) * l') rest =
        _ :: moveLit T readers hreaders un hun (act t g) (T.σ (un y) * l) rest
      rw [ih]
      congr 1
      apply sigma_fin_val_ext
      rw [← hll]
      exact hS l' l g (un y) (finCongr (hun y) j)

/-- A slot permutation moves two equal slots of equal letters to equal slots. -/
theorem perm_slot_congr (h : RT.Perms) {y y' : Fin RT.letters} (e : y' = y) (j' : Fin (RT.readerCount y'))
    (j : Fin (RT.readerCount y)) (hj : j'.val = j.val) :
    (RT.readerAct h y' j').val = (RT.readerAct h y j).val := by
  subst e
  rw [Fin.ext hj]

/-- **A word whose letters are typed from a lift is moved at another lift by the carried label** (Lemma 14.34): when
the letters of `s` are the typed word of its untyped word from `μ`, its move by `g` at the lift `l` is its move by
`act (μ⁻¹ l) g` on the sorts of its own letters. -/
theorem moveLit_eq_move (hS : T.ActsOnSorts readers hreaders act) (g : RT.Perms) :
    ∀ (s : SelWord RT) (μ l : H), s.letters = T.word (s.letters.map un) μ →
      moveLit T readers hreaders un hun g l s = SelWord.move (act (μ⁻¹ * l) g) s
  | [], _, _, _ => rfl
  | ⟨y, j⟩ :: rest, μ, l, hs => by
      have hs' : y = T.lo μ (un y) ∧ SelWord.letters rest = T.word ((SelWord.letters rest).map un) (T.σ (un y) * μ) :=
        List.cons.inj hs
      have ih := moveLit_eq_move hS g rest (T.σ (un y) * μ) (T.σ (un y) * l) hs'.2
      change _ :: moveLit T readers hreaders un hun g (T.σ (un y) * l) rest =
        _ :: SelWord.move (act (μ⁻¹ * l) g) rest
      rw [ih, show (T.σ (un y) * μ)⁻¹ * (T.σ (un y) * l) = μ⁻¹ * l by group]
      congr 1
      apply sigma_fin_val_ext
      refine (hS l μ g (un y) (finCongr (hun y) j)).trans ?_
      exact perm_slot_congr (act (μ⁻¹ * l) g) hs'.1.symm _ j rfl

end Untype

/-! ## Terms over the typed program -/

section Terms

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) (DT : DecoReading RT)

variable (H) in
/-- **The lift of an address of the typed program**: the lift of the typed copy at the address. -/
def addrLift (a : ℕ) : H := liftOfIdx ((a - 1) % Fintype.card H)

/-- **The start lift of a reference**, read off its address: the lift of the typed copy at the address, and for the
genuine dual the lift before its word. -/
def refLift (a : ℕ) (b : Bool) : H :=
  if b then addrLift H a else (selPerm T un (DecoSel.den PT DT (.ref a 1 false)))⁻¹ * addrLift H a

/-- **The move of a term at a lift** (for Lemma 12.4): a reference has its member multiplied by the label carried to its
own start lift, an explicit word is moved letter by letter at the lifts of the walk, the second part of a
concatenation is moved at the lift after the first. -/
def moveTyped (g : RT.Perms) : H → DecoSel RT RT.Perms → DecoSel RT RT.Perms
  | l, .lit s => .lit (moveLit T readers hreaders un hun g l s)
  | l, .ref a m b => .ref a (act ((refLift T un PT DT a b)⁻¹ * l) g * m) b
  | l, .cat x y => .cat (moveTyped g l x) (moveTyped g (selPerm T un (DecoSel.den PT DT x) * l) y)
  | _, .dupRef s a m b => .dupRef s a m b

/-- **A term with its references to empty nodes dropped.** -/
def pruneSel : DecoSel RT RT.Perms → DecoSel RT RT.Perms
  | .lit s => .lit s
  | .ref a m b => if PT.len a = 0 then .lit [] else .ref a m b
  | .cat x y => .cat (pruneSel x) (pruneSel y)
  | .dupRef s a m b => .dupRef s a m b

/-- **A term whose references keep the lifts of their positions from a lift**: every explicit word is the typed word
of its untyped word from the lift of its position, every reference starts at the lift of its position. -/
def LiftUniform : H → DecoSel RT RT.Perms → Prop
  | l₀, .lit s => s.letters = T.word (s.letters.map un) l₀
  | l₀, .ref a _ b => refLift T un PT DT a b = l₀
  | l₀, .cat x y => LiftUniform l₀ x ∧ LiftUniform (selPerm T un (DecoSel.den PT DT x) * l₀) y
  | _, .dupRef _ _ _ _ => False

/-- The empty literal is lift uniform. -/
theorem liftUniform_nil (l : H) : LiftUniform T un PT DT l (.lit []) := rfl

/-! ### Dropping the references to empty nodes -/

/-- Pruning a selection keeps its denotation. -/
theorem den_pruneSel : ∀ σ : DecoSel RT RT.Perms, DecoSel.den PT DT (pruneSel PT σ) = DecoSel.den PT DT σ
  | .lit _ => rfl
  | .ref a m b => by
      unfold pruneSel
      split_ifs with h
      · symm
        rw [DecoSel.den_ref]
        apply List.eq_nil_of_length_eq_zero
        rw [List.length_map, length_decoWordAt, h]
      · rfl
  | .cat x y => by simp only [pruneSel, DecoSel.den_cat, den_pruneSel x, den_pruneSel y]
  | .dupRef _ _ _ _ => rfl

/-- Pruning keeps a selection free of repeated references. -/
theorem noDupRef_pruneSel : ∀ σ : DecoSel RT RT.Perms, NoDupRef σ → NoDupRef (pruneSel PT σ)
  | .lit _, _ => trivial
  | .ref a m b, _ => by
      unfold pruneSel
      split_ifs <;> trivial
  | .cat x y, h => ⟨noDupRef_pruneSel x h.1, noDupRef_pruneSel y h.2⟩
  | .dupRef _ _ _ _, h => h

/-- Pruning commutes with moving. -/
theorem pruneSel_move (h : RT.Perms) :
    ∀ σ : DecoSel RT RT.Perms, pruneSel PT (DecoSel.move h σ) = DecoSel.move h (pruneSel PT σ)
  | .lit _ => rfl
  | .ref a m b => by
      simp only [DecoSel.move, pruneSel]
      split_ifs <;> rfl
  | .cat x y => by simp only [DecoSel.move, pruneSel, pruneSel_move h x, pruneSel_move h y]
  | .dupRef _ _ _ _ => rfl

/-! ### The move of a term -/

/-- The letters of the denotation of a moved typed selection are those of the original. -/
theorem letters_den_moveTyped (g : RT.Perms) : ∀ (l : H) (σ : DecoSel RT RT.Perms),
    SelWord.letters (DecoSel.den PT DT (moveTyped T readers hreaders un hun act PT DT g l σ)) =
      SelWord.letters (DecoSel.den PT DT σ)
  | l, .lit s => letters_moveLit T readers hreaders un hun g l s
  | l, .ref a m b => by
      simp only [moveTyped]
      rw [letters_den_ref, letters_den_ref]
  | l, .cat x y => by
      simp only [moveTyped, DecoSel.den_cat, SelWord.letters, List.map_append]
      rw [← SelWord.letters, ← SelWord.letters, letters_den_moveTyped g l x, letters_den_moveTyped g _ y]
  | _, .dupRef _ _ _ _ => rfl

/-- Moving a typed selection keeps the permutation of its denotation. -/
theorem selPerm_den_moveTyped (g : RT.Perms) (l : H) (σ : DecoSel RT RT.Perms) :
    selPerm T un (DecoSel.den PT DT (moveTyped T readers hreaders un hun act PT DT g l σ)) =
      selPerm T un (DecoSel.den PT DT σ) := by
  unfold selPerm
  rw [letters_den_moveTyped]

/-- Moving a typed selection keeps its length. -/
theorem len_moveTyped (g : RT.Perms) (l : H) (σ : DecoSel RT RT.Perms) :
    DecoSel.len PT (moveTyped T readers hreaders un hun act PT DT g l σ) = DecoSel.len PT σ := by
  have h := congrArg List.length (letters_den_moveTyped T readers hreaders un hun act PT DT g l σ)
  simp only [SelWord.letters, List.length_map] at h
  rw [DecoSel.len_eq PT DT, DecoSel.len_eq PT DT σ, h]

/-- Moving a typed selection keeps it free of repeated references. -/
theorem noDupRef_moveTyped (g : RT.Perms) : ∀ (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
    NoDupRef (moveTyped T readers hreaders un hun act PT DT g l σ)
  | _, .lit _, _ => trivial
  | _, .ref _ _ _, _ => trivial
  | l, .cat x y, h => ⟨noDupRef_moveTyped g l x h.1, noDupRef_moveTyped g _ y h.2⟩
  | _, .dupRef _ _ _ _, h => h

/-- Pruning commutes with moving typed selections. -/
theorem pruneSel_moveTyped (g : RT.Perms) : ∀ (l : H) (σ : DecoSel RT RT.Perms),
    pruneSel PT (moveTyped T readers hreaders un hun act PT DT g l σ) =
      moveTyped T readers hreaders un hun act PT DT g l (pruneSel PT σ)
  | _, .lit _ => rfl
  | l, .ref a m b => by
      simp only [moveTyped, pruneSel]
      split_ifs <;> rfl
  | l, .cat x y => by
      simp only [moveTyped, pruneSel]
      rw [pruneSel_moveTyped g l x, pruneSel_moveTyped g _ y, den_pruneSel]
  | _, .dupRef _ _ _ _ => rfl

/-- **The move of a term whose references keep the lifts of their positions** from `l₀` is the move of the term by the
label carried from `l` to `l₀`. -/
theorem moveTyped_of_liftUniform (hS : T.ActsOnSorts readers hreaders act) (g : RT.Perms) :
    ∀ (σ : DecoSel RT RT.Perms) (l₀ l : H), LiftUniform T un PT DT l₀ σ →
      moveTyped T readers hreaders un hun act PT DT g l σ = DecoSel.move (act (l₀⁻¹ * l) g) σ
  | .lit s, l₀, l, h => by
      simp only [moveTyped, DecoSel.move]
      rw [moveLit_eq_move T readers hreaders un hun act hS g s l₀ l h]
  | .ref a m b, l₀, l, h => by
      simp only [moveTyped, DecoSel.move]
      change refLift T un PT DT a b = l₀ at h
      rw [h]
  | .cat x y, l₀, l, h => by
      simp only [moveTyped, DecoSel.move]
      rw [moveTyped_of_liftUniform hS g x l₀ l h.1, moveTyped_of_liftUniform hS g y _ _ h.2,
        show (selPerm T un (DecoSel.den PT DT x) * l₀)⁻¹ * (selPerm T un (DecoSel.den PT DT x) * l) = l₀⁻¹ * l by
          group]
  | .dupRef _ _ _ _, _, _, h => h.elim

/-- **The selected word of a moved term is the moved selected word** (Lemma 14.34, the move at the lifts), when every
reference has the typed word of its untyped word from its start lift. -/
theorem den_moveTyped (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
    (g : RT.Perms) : ∀ (σ : DecoSel RT RT.Perms) (l : H), NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (moveTyped T readers hreaders un hun act PT DT g l σ)) =
        T.moveSel readers hreaders g l (untypeSel readers un hun (DecoSel.den PT DT σ))
  | .lit s, l, _ => untypeSel_moveLit T readers hreaders un hun g l s
  | .ref a m b, l, _ => by
      change untypeSel readers un hun (DecoSel.den PT DT
          (DecoSel.move (act ((refLift T un PT DT a b)⁻¹ * l) g) (.ref a m b))) = _
      rw [DecoSel.den_move, ← moveLit_eq_move T readers hreaders un hun act hS g _ _ l (hcons a m b),
        untypeSel_moveLit]
  | .cat x y, l, h => by
      simp only [moveTyped, DecoSel.den_cat, untypeSel_append]
      rw [den_moveTyped hS hcons g x l h.1, den_moveTyped hS hcons g y _ h.2,
        moveSel_append_lift T readers hreaders g, selPerm_eq_letters T readers un hun]
  | .dupRef _ _ _ _, _, h => h.elim

/-- **Two moves of a term at one lift are the move by the product**, when the action is by group morphisms. -/
theorem moveTyped_moveTyped (hmul : ∀ t a b, act t (a * b) = act t a * act t b) (a b : RT.Perms) :
    ∀ (l : H) (σ : DecoSel RT RT.Perms),
      moveTyped T readers hreaders un hun act PT DT a l (moveTyped T readers hreaders un hun act PT DT b l σ) =
        moveTyped T readers hreaders un hun act PT DT (a * b) l σ
  | l, .lit s => by
      simp only [moveTyped]
      rw [moveLit_moveLit]
  | l, .ref i m fb => by
      simp only [moveTyped, hmul, mul_assoc]
  | l, .cat x y => by
      simp only [moveTyped]
      rw [moveTyped_moveTyped hmul a b l x, selPerm_den_moveTyped, moveTyped_moveTyped hmul a b _ y]
  | _, .dupRef _ _ _ _ => rfl

/-- **A move of a term at one lift is a move at another**, by the label carried by the action of the lift between
them. -/
theorem moveTyped_lift (hS : T.ActsOnSorts readers hreaders act)
    (hcomp : ∀ s t g, act (s * t) g = act s (act t g)) (g : RT.Perms) :
    ∀ (σ : DecoSel RT RT.Perms) (l l' : H),
      moveTyped T readers hreaders un hun act PT DT g l' σ =
        moveTyped T readers hreaders un hun act PT DT (act (l⁻¹ * l') g) l σ
  | .lit s, l, l' => by
      simp only [moveTyped]
      rw [moveLit_lift T readers hreaders un hun act hS g (l⁻¹ * l') s l l' rfl]
  | .ref i m fb, l, l' => by
      simp only [moveTyped]
      rw [← hcomp, show (refLift T un PT DT i fb)⁻¹ * l * (l⁻¹ * l') = (refLift T un PT DT i fb)⁻¹ * l' by group]
  | .cat x y, l, l' => by
      simp only [moveTyped]
      rw [moveTyped_lift hS hcomp g x l l', moveTyped_lift hS hcomp g y (selPerm T un (DecoSel.den PT DT x) * l),
        show (selPerm T un (DecoSel.den PT DT x) * l)⁻¹ * (selPerm T un (DecoSel.den PT DT x) * l') = l⁻¹ * l' by
          group]
  | .dupRef _ _ _ _, _, _ => rfl

/-- **The move by the unit is the identity**, when the action is by group morphisms. -/
theorem moveTyped_one (hmul : ∀ t a b, act t (a * b) = act t a * act t b) :
    ∀ (l : H) (σ : DecoSel RT RT.Perms), moveTyped T readers hreaders un hun act PT DT 1 l σ = σ
  | l, .lit s => by
      simp only [moveTyped]
      rw [moveLit_one]
  | l, .ref i m fb => by
      have h1 : act ((refLift T un PT DT i fb)⁻¹ * l) 1 = 1 :=
        mul_left_cancel (a := act ((refLift T un PT DT i fb)⁻¹ * l) 1)
          (by rw [← hmul, one_mul, mul_one])
      simp only [moveTyped, h1, one_mul]
  | l, .cat x y => by
      simp only [moveTyped]
      rw [moveTyped_one hmul l x, moveTyped_one hmul _ y]
  | _, .dupRef _ _ _ _ => rfl

/-! ### Cuts and moves -/

variable (hS : T.ActsOnSorts readers hreaders act)

include hS in
/-- **The pruned prefix of a moved term is the moved pruned prefix**, when along one path of the program the pruned
prefix of a reference keeps the lifts of its positions from the start lift of the reference. -/
theorem pruneSel_take_moveTyped
    (htake : ∀ (a : ℕ) (m : RT.Perms) (b : Bool) (k : ℕ),
      LiftUniform T un PT DT (refLift T un PT DT a b) (pruneSel PT (DecoSel.refTake PT DT a m b k)))
    (g : RT.Perms) : ∀ (σ : DecoSel RT RT.Perms) (k : ℕ) (l : H), NoDupRef σ →
      pruneSel PT (DecoSel.take PT DT k (moveTyped T readers hreaders un hun act PT DT g l σ)) =
        moveTyped T readers hreaders un hun act PT DT g l (pruneSel PT (DecoSel.take PT DT k σ))
  | .lit s, k, l, _ => by
      simp only [moveTyped, DecoSel.take, pruneSel]
      rw [moveLit_take]
  | .ref a m b, k, l, _ => by
      simp only [moveTyped, DecoSel.take]
      rw [DecoSel.refTake_move, pruneSel_move,
        moveTyped_of_liftUniform T readers hreaders un hun act PT DT hS g _ _ l (htake a m b k)]
  | .cat x y, k, l, h => by
      simp only [moveTyped, DecoSel.take, len_moveTyped]
      split_ifs with hk
      · exact pruneSel_take_moveTyped htake g x k l h.1
      · simp only [pruneSel, moveTyped]
        rw [pruneSel_moveTyped, pruneSel_take_moveTyped htake g y _ _ h.2, den_pruneSel]
  | .dupRef _ _ _ _, _, _, h => h.elim

include hS in
/-- **The pruned suffix of a moved term is the moved pruned suffix**, moved at the lift after the prefix, when along
one path of the program the pruned suffix of a reference keeps the lifts of its positions. -/
theorem pruneSel_drop_moveTyped
    (hdrop : ∀ (a : ℕ) (m : RT.Perms) (b : Bool) (k : ℕ),
      LiftUniform T un PT DT (selPerm T un ((DecoSel.den PT DT (.ref a m b)).take k) * refLift T un PT DT a b)
        (pruneSel PT (DecoSel.refDrop PT DT a m b k)))
    (g : RT.Perms) : ∀ (σ : DecoSel RT RT.Perms) (k : ℕ) (l : H), NoDupRef σ →
      pruneSel PT (DecoSel.drop PT DT k (moveTyped T readers hreaders un hun act PT DT g l σ)) =
        moveTyped T readers hreaders un hun act PT DT g (selPerm T un ((DecoSel.den PT DT σ).take k) * l)
          (pruneSel PT (DecoSel.drop PT DT k σ))
  | .lit s, k, l, _ => by
      simp only [moveTyped, DecoSel.drop, pruneSel]
      rw [moveLit_drop]
      rfl
  | .ref a m b, k, l, _ => by
      simp only [moveTyped, DecoSel.drop]
      rw [DecoSel.refDrop_move, pruneSel_move,
        moveTyped_of_liftUniform T readers hreaders un hun act PT DT hS g _ _ _ (hdrop a m b k),
        show (selPerm T un ((DecoSel.den PT DT (.ref a m b)).take k) * refLift T un PT DT a b)⁻¹ *
          (selPerm T un ((DecoSel.den PT DT (.ref a m b)).take k) * l) = (refLift T un PT DT a b)⁻¹ * l by group]
  | .cat x y, k, l, h => by
      have hx : DecoSel.len PT x = (DecoSel.den PT DT x).length := DecoSel.len_eq PT DT x
      simp only [moveTyped, DecoSel.drop, len_moveTyped]
      split_ifs with hk
      · rw [pruneSel_drop_moveTyped hdrop g y _ _ h.2, DecoSel.den_cat, List.take_append,
          List.take_of_length_le (l := DecoSel.den PT DT x) (by omega), selPerm_append, mul_assoc, ← hx]
      · simp only [pruneSel, moveTyped]
        rw [pruneSel_drop_moveTyped hdrop g x k l h.1, pruneSel_moveTyped, den_pruneSel, DecoSel.den_drop,
          DecoSel.den_cat, List.take_append_of_le_length (by omega), ← mul_assoc, ← selPerm_append,
          List.take_append_drop]
  | .dupRef _ _ _ _, _, _, h => h.elim

end Terms

/-! ## The references of the typed program keep their lifts -/

section TypedProgram

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (un : Fin RT.letters → Fin n) (lo : Letter → Fin n) (tl : Letter → H → Letter)
  (P : DecoProgram) (DT : DecoReading RT)

/-- The untyped letters of the decorated word of a port. -/
abbrev portLetters (i : ℕ) (b : Bool) : List (Fin n) := ((decoWordAt P i b).map Prod.fst).map lo

/-- The untyped letters of the port of an address read by the node `i`: none at an address not before `i`. -/
def childLetters (i j : ℕ) (b : Bool) : List (Fin n) := if j < i then portLetters lo P j b else []

/-- The permutation of the untyped word of a node. -/
abbrev decoNodePerm (j : ℕ) : H := wordPerm T.σ (portLetters lo P j true)

/-- The letters of the decorated word before an address are the child letters. -/
theorem decoWordBefore_map (i j : ℕ) : (decoWordBefore P i j).map lo = childLetters lo P i j true := by
  unfold decoWordBefore childLetters
  split_ifs <;> rfl

/-- The child letters have the length of the child when it is earlier and are empty otherwise. -/
theorem length_childLetters (i j : ℕ) (b : Bool) :
    (childLetters lo P i j b).length = if j < i then P.len j else 0 := by
  unfold childLetters
  split_ifs <;> simp

/-- The port letters of a concatenation node are the child letters of its two children. -/
theorem portLetters_cat {i j j' : ℕ} (hn : P.node i = .cat j j') :
    portLetters lo P i true = childLetters lo P i j true ++ childLetters lo P i j' true ∧
      portLetters lo P i false = childLetters lo P i j' false ++ childLetters lo P i j false := by
  have hw : P.word i = (if j < i then P.word j else []) ++ (if j' < i then P.word j' else []) := by
    rw [DecoProgram.word_eq_node, hn]
    rfl
  unfold childLetters
  constructor
  · simp only [portLetters, decoWordAt, ↓reduceIte, hw]
    split_ifs <;> simp
  · simp only [portLetters, decoWordAt, Bool.false_eq_true, ↓reduceIte, hw]
    split_ifs <;> simp

/-- The port letters of a dual node are the child letters of its argument in the other orientation. -/
theorem portLetters_dual {i j : ℕ} (hn : P.node i = .dual j) (b : Bool) :
    portLetters lo P i b = childLetters lo P i j (!b) := by
  have hw : P.word i = (if j < i then P.word j else []).reverse.map DecoLetter.dual := by
    rw [DecoProgram.word_eq_node, hn]
    rfl
  unfold childLetters
  cases b
  · simp only [portLetters, decoWordAt, Bool.false_eq_true, ↓reduceIte, hw, Bool.not_false]
    split_ifs
    · simp [List.map_reverse, Function.comp_def, decoLetter_dual_dual]
    · simp
  · simp only [portLetters, decoWordAt, ↓reduceIte, hw, Bool.not_true, Bool.false_eq_true]
    split_ifs <;> simp

/-- The port letters of a decoration node are the child letters of its argument. -/
theorem portLetters_deco {i h j : ℕ} (hn : P.node i = .deco h j) (b : Bool) :
    portLetters lo P i b = childLetters lo P i j b := by
  have hw : P.word i = (if j < i then P.word j else []).map (DecoLetter.decorate h) := by
    rw [DecoProgram.word_eq_node, hn]
    rfl
  unfold childLetters
  cases b
  · simp only [portLetters, decoWordAt, Bool.false_eq_true, ↓reduceIte, hw]
    split_ifs <;> simp [List.map_reverse, Function.comp_def, DecoLetter.dual, DecoLetter.decorate]
  · simp only [portLetters, decoWordAt, ↓reduceIte, hw]
    split_ifs <;> simp [Function.comp_def, DecoLetter.decorate]

variable (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hlo : ∀ x l, DT.lo (tl x l) = T.lo l (lo x)) (hunlo : ∀ l a, un (T.lo l a) = a)

omit [Fintype H] in
include hmate in
/-- The untyped letters of the genuine dual of a port have the inverse permutation. -/
theorem wordPerm_portLetters_false (j : ℕ) :
    wordPerm T.σ (portLetters lo P j false) = (decoNodePerm T lo P j)⁻¹ := by
  simp only [portLetters, decoNodePerm, decoWordAt, Bool.false_eq_true, ↓reduceIte, ← wordPerm_dualWord hmate]
  congr 2
  simp [WordNode.dualWord, DecoLetter.dual, List.map_reverse, Function.comp_def]

omit [Fintype H] in
include hmate in
/-- The permutation of the child letters in the other orientation is the inverse. -/
theorem wordPerm_childLetters_false (i j : ℕ) :
    wordPerm T.σ (childLetters lo P i j false) = (wordPerm T.σ (childLetters lo P i j true))⁻¹ := by
  unfold childLetters
  split_ifs
  · exact wordPerm_portLetters_false T lo P hmate j
  · simp

omit [Fintype H] in
include hunlo in
/-- The untyped letters of a typed word are the untyped word. -/
theorem map_un_word : ∀ (u : List (Fin n)) (l : H), (T.word u l).map un = u
  | [], _ => rfl
  | a :: u, l => by
      simp only [LiftedLetters.word, List.map_cons, hunlo, map_un_word u]

include hmate hdual in
/-- The typed address of a node has the length of the node. -/
theorem len_typedAddr_deco (i : ℕ) (l : H) : (typedDecoProgram T lo tl P).len (typedAddr i l) = P.len i := by
  unfold DecoProgram.len
  rw [word_typedDecoProgram, length_typedDecoWord hmate hdual]

/-- The typed address zero has length zero. -/
theorem len_typed_zero : (typedDecoProgram T lo tl P).len 0 = 0 := by
  unfold DecoProgram.len
  rw [word_typedDecoProgram_zero]
  rfl

/-- A reference at typed address zero denotes the empty word. -/
theorem den_ref_typed_zero (m : RT.Perms) (b : Bool) :
    DecoSel.den (typedDecoProgram T lo tl P) DT (.ref 0 m b) = [] := by
  rw [DecoSel.den_ref]
  apply List.eq_nil_of_length_eq_zero
  rw [List.length_map, length_decoWordAt, len_typed_zero]

include hmate hdual hlo in
/-- **A reference to a typed copy has the typed word of its port from its start lift.** -/
theorem letters_den_typedAddr (i : ℕ) (μ : H) (m : RT.Perms) (b : Bool) :
    SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P) DT (.ref (typedAddr i μ) m b)) =
      T.word (portLetters lo P i b) (if b then μ else decoNodePerm T lo P i * μ) := by
  have e : typedAddr i μ = (typedDecoPort T lo P (i, b) (if b then μ else decoNodePerm T lo P i * μ)).1 := by
    cases b <;> simp [typedDecoPort, decoNodePerm, portLetters, decoWordAt]
  rw [e]
  exact letters_den_ref_typed hmate hdual P DT hlo i b _ m

include hmate hdual hlo hunlo in
/-- The permutation of a reference at a typed address is the permutation of its port letters. -/
theorem selPerm_den_typedAddr (i : ℕ) (μ : H) (m : RT.Perms) (b : Bool) :
    selPerm T un (DecoSel.den (typedDecoProgram T lo tl P) DT (.ref (typedAddr i μ) m b)) =
      wordPerm T.σ (portLetters lo P i b) := by
  unfold selPerm
  rw [letters_den_typedAddr T lo tl P DT hmate hdual hlo, map_un_word T un hunlo]

/-- The lift of a typed address is its lift component. -/
theorem addrLift_typedAddr (i : ℕ) (μ : H) : addrLift H (typedAddr i μ) = μ := by
  unfold addrLift typedAddr
  have he := (Fintype.equivFin H μ).isLt
  rw [show 1 + (i * Fintype.card H + ↑(Fintype.equivFin H μ)) - 1 = ↑(Fintype.equivFin H μ) + i * Fintype.card H by
    omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he, liftOfIdx_equivFin]

/-- A positive address is the typed address of its node and lift. -/
theorem typedAddr_addrLift {a : ℕ} (ha : 1 ≤ a) : typedAddr ((a - 1) / Fintype.card H) (addrLift H a) = a := by
  have hc : 0 < Fintype.card H := Fintype.card_pos
  have hm : (a - 1) % Fintype.card H < Fintype.card H := Nat.mod_lt _ hc
  have hd := Nat.div_add_mod' (a - 1) (Fintype.card H)
  unfold typedAddr addrLift liftOfIdx
  rw [dite_eq_left hm, Equiv.apply_symm_apply]
  show 1 + ((a - 1) / Fintype.card H * Fintype.card H + (a - 1) % Fintype.card H) = a
  omega

include hmate hdual hlo hunlo in
/-- **The start lift of a typed copy read in an orientation**: its lift, or the lift after its word for the dual. -/
theorem refLift_typedAddr (i : ℕ) (μ : H) (b : Bool) :
    refLift T un (typedDecoProgram T lo tl P) DT (typedAddr i μ) b = if b then μ else decoNodePerm T lo P i * μ := by
  unfold refLift
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [selPerm_den_typedAddr T un lo tl P DT hmate hdual hlo hunlo, wordPerm_portLetters_false T lo P hmate,
      inv_inv, addrLift_typedAddr]
  · simp only [↓reduceIte]
    exact addrLift_typedAddr i μ

include hmate hdual hlo hunlo in
/-- **Every reference of the typed program has the typed word of its untyped word from its start lift.** -/
theorem refCons_typed (a : ℕ) (m : RT.Perms) (b : Bool) :
    SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P) DT (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P) DT (.ref a m b))).map un)
        (refLift T un (typedDecoProgram T lo tl P) DT a b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [den_ref_typed_zero]
    rfl
  · rw [← typedAddr_addrLift (H := H) ha, letters_den_typedAddr T lo tl P DT hmate hdual hlo, map_un_word T un hunlo,
      refLift_typedAddr T un lo tl P DT hmate hdual hlo hunlo]

/-- Pruning a taken reference of length zero gives the empty literal. -/
theorem pruneSel_refTake_of_len {PT : DecoProgram} {a : ℕ} (h : PT.len a = 0) (m : RT.Perms) (b : Bool) (k : ℕ) :
    pruneSel PT (DecoSel.refTake PT DT a m b k) = .lit [] := by
  rw [DecoSel.refTake, ite_eq_left (by omega)]
  simp [pruneSel, h]

/-- Pruning a dropped reference of length zero gives the empty literal. -/
theorem pruneSel_refDrop_of_len {PT : DecoProgram} {a : ℕ} (h : PT.len a = 0) (m : RT.Perms) (b : Bool) (k : ℕ) :
    pruneSel PT (DecoSel.refDrop PT DT a m b k) = .lit [] := by
  rw [DecoSel.refDrop]
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    simp [pruneSel, h]
  · rw [ite_eq_right hk, ite_eq_left (by omega)]
    rfl

/-- Pruning a reference gives the empty literal for length zero and the reference otherwise. -/
theorem pruneSel_ref (PT : DecoProgram) (a : ℕ) (m : RT.Perms) (b : Bool) :
    pruneSel PT (.ref a m b) = if PT.len a = 0 then .lit [] else .ref a m b := rfl

omit [Fintype H] in
/-- The permutation of a prefix is the permutation of the prefix of the letters. -/
theorem selPerm_take (s : SelWord RT) (k : ℕ) :
    selPerm T un (s.take k) = wordPerm T.σ ((s.letters.map un).take k) := by
  simp [selPerm, SelWord.letters, List.map_take]

omit [Fintype H] in
/-- The permutation of a suffix is the permutation of the suffix of the letters. -/
theorem selPerm_drop (s : SelWord RT) (k : ℕ) :
    selPerm T un (s.drop k) = wordPerm T.σ ((s.letters.map un).drop k) := by
  simp [selPerm, SelWord.letters, List.map_drop]

include hmate hdual hlo hunlo in
/-- A pruned reference to a typed copy keeps the start lift of the copy. -/
theorem liftUniform_pruneSel_typedAddr (j : ℕ) (μ : H) (b : Bool) (m : RT.Perms) :
    LiftUniform T un (typedDecoProgram T lo tl P) DT (if b then μ else decoNodePerm T lo P j * μ)
      (pruneSel (typedDecoProgram T lo tl P) (.ref (typedAddr j μ) m b)) := by
  rw [pruneSel_ref]
  by_cases hz : (typedDecoProgram T lo tl P).len (typedAddr j μ) = 0
  · rw [ite_eq_left hz]
    exact liftUniform_nil ..
  · rw [ite_eq_right hz]
    exact refLift_typedAddr T un lo tl P DT hmate hdual hlo hunlo j μ b

include hmate hdual in
/-- The length of the typed copy of an address read by the node `i`. -/
theorem len_child (i j : ℕ) (μ : H) (b : Bool) :
    (typedDecoProgram T lo tl P).len (if j < i then typedAddr j μ else 0) = (childLetters lo P i j b).length := by
  rw [length_childLetters]
  by_cases hj : j < i
  · rw [ite_eq_left hj, ite_eq_left hj]
    exact len_typedAddr_deco T lo tl P hmate hdual j μ
  · rw [ite_eq_right hj, ite_eq_right hj]
    exact len_typed_zero T lo tl P

include hmate hdual hlo hunlo in
/-- The untyped letters of a reference to an address read by the node `i`. -/
theorem unLetters_child (i j : ℕ) (μ : H) (m : RT.Perms) (b : Bool) :
    (SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P) DT
      (.ref (if j < i then typedAddr j μ else 0) m b))).map un = childLetters lo P i j b := by
  unfold childLetters
  split_ifs
  · rw [letters_den_typedAddr T lo tl P DT hmate hdual hlo, map_un_word T un hunlo]
  · rw [den_ref_typed_zero]
    rfl

include hmate hdual hlo hunlo in
/-- **The pruned prefix of a typed copy keeps the lifts of its positions** from the start lift of the copy
(Lemma 14.34): along one path of the typed program the children of a concatenation are read from the lifts after the
parts before them, a dual from the lift after its word, a decoration at the lift of its node. -/
theorem liftUniform_refTake_typed : ∀ (i : ℕ) (m : RT.Perms) (b : Bool) (k : ℕ) (μ : H),
    LiftUniform T un (typedDecoProgram T lo tl P) DT (if b then μ else decoNodePerm T lo P i * μ)
      (pruneSel (typedDecoProgram T lo tl P)
        (DecoSel.refTake (typedDecoProgram T lo tl P) DT (typedAddr i μ) m b k)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro m b k μ
  have child : ∀ (j : ℕ) (μ' : H) (b' : Bool) (m' : RT.Perms) (k' : ℕ) (s : H),
      (j < i → s = if b' then μ' else decoNodePerm T lo P j * μ') →
      LiftUniform T un (typedDecoProgram T lo tl P) DT s (pruneSel (typedDecoProgram T lo tl P)
        (DecoSel.refTake (typedDecoProgram T lo tl P) DT (if j < i then typedAddr j μ' else 0) m' b' k')) := by
    intro j μ' b' m' k' s hs
    by_cases hj : j < i
    · rw [ite_eq_left hj, hs hj]
      exact ih j hj m' b' k' μ'
    · rw [ite_eq_right hj, pruneSel_refTake_of_len DT (len_typed_zero T lo tl P)]
      exact liftUniform_nil ..
  have refChild : ∀ (j : ℕ) (μ' : H) (b' : Bool) (m' : RT.Perms) (s : H),
      (j < i → s = if b' then μ' else decoNodePerm T lo P j * μ') →
      LiftUniform T un (typedDecoProgram T lo tl P) DT s
        (pruneSel (typedDecoProgram T lo tl P) (.ref (if j < i then typedAddr j μ' else 0) m' b')) := by
    intro j μ' b' m' s hs
    by_cases hj : j < i
    · rw [ite_eq_left hj, hs hj]
      exact liftUniform_pruneSel_typedAddr T un lo tl P DT hmate hdual hlo hunlo j μ' b' m'
    · rw [ite_eq_right hj, pruneSel_ref, ite_eq_left (len_typed_zero T lo tl P)]
      exact liftUniform_nil ..
  have permChild : ∀ (j : ℕ) (μ' : H) (b' : Bool) (m' : RT.Perms),
      selPerm T un (DecoSel.den (typedDecoProgram T lo tl P) DT
        (pruneSel (typedDecoProgram T lo tl P) (.ref (if j < i then typedAddr j μ' else 0) m' b'))) =
        wordPerm T.σ (childLetters lo P i j b') := by
    intro j μ' b' m'
    rw [den_pruneSel]
    unfold selPerm
    rw [unLetters_child T un lo tl P DT hmate hdual hlo hunlo]
  have hW : ∀ j, j < i → wordPerm T.σ (childLetters lo P i j true) = decoNodePerm T lo P j := fun j hj => by
    unfold childLetters
    rw [ite_eq_left hj]
  rw [DecoSel.refTake, len_typedAddr_deco T lo tl P hmate hdual]
  by_cases hlen : P.len i ≤ k
  · rw [ite_eq_left hlen]
    exact liftUniform_pruneSel_typedAddr T un lo tl P DT hmate hdual hlo hunlo i μ b m
  · rw [ite_eq_right hlen]
    have hi : i < P.length := by
      by_contra hi
      exact hlen (by
        unfold DecoProgram.len
        rw [DecoProgram.word_of_length_le P (Nat.le_of_not_lt hi)]
        simp)
    have hnode := node_typedDecoProgram_addr T lo tl hi μ
    unfold typedDecoNode at hnode
    rcases hn : P.node i with _ | p | ⟨j, j'⟩ | j | ⟨h, j⟩ <;> rw [hn] at hnode <;> dsimp only at hnode <;>
      rw [hnode]
    · exact liftUniform_nil ..
    · exact liftUniform_nil ..
    · have h1 : (if j < i then typedAddr j μ else 0) < typedAddr i μ := by
        by_cases hj : j < i
        · rw [ite_eq_left hj]
          exact typedAddr_lt hj μ μ
        · rw [ite_eq_right hj]
          exact typedAddr_pos i μ
      have h2 : (if j' < i then typedAddr j' (wordPerm T.σ ((decoWordBefore P i j).map lo) * μ) else 0) <
          typedAddr i μ := by
        by_cases hj' : j' < i
        · rw [ite_eq_left hj']
          exact typedAddr_lt hj' μ _
        · rw [ite_eq_right hj']
          exact typedAddr_pos i μ
      dsimp only
      rw [dite_eq_left h1, dite_eq_left h2, decoWordBefore_map]
      have hWi : decoNodePerm T lo P i =
          wordPerm T.σ (childLetters lo P i j' true) * wordPerm T.σ (childLetters lo P i j true) := by
        rw [decoNodePerm, (portLetters_cat lo P hn).1, wordPerm_append]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [len_child T lo tl P hmate hdual i j' _ false]
        by_cases hk : k ≤ (childLetters lo P i j' false).length
        · rw [ite_eq_left hk]
          exact child j' _ false m k (decoNodePerm T lo P i * μ) (fun hj' => by
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hWi, hW j' hj', mul_assoc])
        · rw [ite_eq_right hk]
          refine ⟨refChild j' _ false m (decoNodePerm T lo P i * μ) (fun hj' => by
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hWi, hW j' hj', mul_assoc]), ?_⟩
          rw [permChild, wordPerm_childLetters_false T lo P hmate]
          exact child j μ false m _ ((wordPerm T.σ (childLetters lo P i j' true))⁻¹ * (decoNodePerm T lo P i * μ))
            (fun hj => by
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hWi, hW j hj]
              group)
      · simp only [↓reduceIte]
        rw [len_child T lo tl P hmate hdual i j μ true]
        by_cases hk : k ≤ (childLetters lo P i j true).length
        · rw [ite_eq_left hk]
          exact child j μ true m k μ (fun _ => by simp)
        · rw [ite_eq_right hk]
          refine ⟨refChild j μ true m μ (fun _ => by simp), ?_⟩
          rw [permChild]
          exact child j' _ true m _ (wordPerm T.σ (childLetters lo P i j true) * μ) (fun _ => by simp)
    · have hc : (if j < i then typedAddr j ((wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ * μ) else 0) <
          typedAddr i μ := by
        by_cases hj : j < i
        · rw [ite_eq_left hj]
          exact typedAddr_lt hj μ _
        · rw [ite_eq_right hj]
          exact typedAddr_pos i μ
      dsimp only
      rw [dite_eq_left hc]
      refine child j _ (!b) m k _ (fun hj => ?_)
      have hWi : decoNodePerm T lo P i = (decoNodePerm T lo P j)⁻¹ := by
        rw [decoNodePerm, portLetters_dual lo P hn true, Bool.not_true, wordPerm_childLetters_false T lo P hmate,
          hW j hj]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, hWi]
        rfl
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact (mul_inv_cancel_left _ μ).symm
    · have hc : (if j < i then typedAddr j μ else 0) < typedAddr i μ := by
        by_cases hj : j < i
        · rw [ite_eq_left hj]
          exact typedAddr_lt hj μ μ
        · rw [ite_eq_right hj]
          exact typedAddr_pos i μ
      dsimp only
      rw [dite_eq_left hc]
      refine child j μ b _ k _ (fun hj => ?_)
      have hWi : decoNodePerm T lo P i = decoNodePerm T lo P j := by
        rw [decoNodePerm, portLetters_deco lo P hn true, hW j hj]
      rw [hWi]

include hmate hdual hlo hunlo in
/-- **The pruned suffix of a typed copy keeps the lifts of its positions** from the lift after the
prefix (Lemma 14.34). -/
theorem liftUniform_refDrop_typed : ∀ (i : ℕ) (m : RT.Perms) (b : Bool) (k : ℕ) (μ : H),
    LiftUniform T un (typedDecoProgram T lo tl P) DT
      (wordPerm T.σ ((portLetters lo P i b).take k) * (if b then μ else decoNodePerm T lo P i * μ))
      (pruneSel (typedDecoProgram T lo tl P)
        (DecoSel.refDrop (typedDecoProgram T lo tl P) DT (typedAddr i μ) m b k)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro m b k μ
  have child : ∀ (j : ℕ) (μ' : H) (b' : Bool) (m' : RT.Perms) (k' : ℕ) (s : H),
      (j < i → s = wordPerm T.σ ((portLetters lo P j b').take k') *
        (if b' then μ' else decoNodePerm T lo P j * μ')) →
      LiftUniform T un (typedDecoProgram T lo tl P) DT s (pruneSel (typedDecoProgram T lo tl P)
        (DecoSel.refDrop (typedDecoProgram T lo tl P) DT (if j < i then typedAddr j μ' else 0) m' b' k')) := by
    intro j μ' b' m' k' s hs
    by_cases hj : j < i
    · rw [ite_eq_left hj, hs hj]
      exact ih j hj m' b' k' μ'
    · rw [ite_eq_right hj, pruneSel_refDrop_of_len DT (len_typed_zero T lo tl P)]
      exact liftUniform_nil ..
  have refChild : ∀ (j : ℕ) (μ' : H) (b' : Bool) (m' : RT.Perms) (s : H),
      (j < i → s = if b' then μ' else decoNodePerm T lo P j * μ') →
      LiftUniform T un (typedDecoProgram T lo tl P) DT s
        (pruneSel (typedDecoProgram T lo tl P) (.ref (if j < i then typedAddr j μ' else 0) m' b')) := by
    intro j μ' b' m' s hs
    by_cases hj : j < i
    · rw [ite_eq_left hj, hs hj]
      exact liftUniform_pruneSel_typedAddr T un lo tl P DT hmate hdual hlo hunlo j μ' b' m'
    · rw [ite_eq_right hj, pruneSel_ref, ite_eq_left (len_typed_zero T lo tl P)]
      exact liftUniform_nil ..
  have permChild : ∀ (j : ℕ) (μ' : H) (b' : Bool) (m' : RT.Perms) (k' : ℕ),
      selPerm T un (DecoSel.den (typedDecoProgram T lo tl P) DT (pruneSel (typedDecoProgram T lo tl P)
        (DecoSel.refDrop (typedDecoProgram T lo tl P) DT (if j < i then typedAddr j μ' else 0) m' b' k'))) =
        wordPerm T.σ ((childLetters lo P i j b').drop k') := by
    intro j μ' b' m' k'
    rw [den_pruneSel, DecoSel.den_refDrop, selPerm_drop, unLetters_child T un lo tl P DT hmate hdual hlo hunlo]
  have hW : ∀ j, j < i → wordPerm T.σ (childLetters lo P i j true) = decoNodePerm T lo P j := fun j hj => by
    unfold childLetters
    rw [ite_eq_left hj]
  have hP : ∀ j b', j < i → childLetters lo P i j b' = portLetters lo P j b' := fun j b' hj => by
    unfold childLetters
    rw [ite_eq_left hj]
  rw [DecoSel.refDrop, len_typedAddr_deco T lo tl P hmate hdual]
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left rfl, List.take_zero, wordPerm_nil, one_mul]
    exact liftUniform_pruneSel_typedAddr T un lo tl P DT hmate hdual hlo hunlo i μ b m
  rw [ite_eq_right hk0]
  by_cases hlen : P.len i ≤ k
  · rw [ite_eq_left hlen]
    exact liftUniform_nil ..
  rw [ite_eq_right hlen]
  have hi : i < P.length := by
    by_contra hi
    exact hlen (by
      unfold DecoProgram.len
      rw [DecoProgram.word_of_length_le P (Nat.le_of_not_lt hi)]
      simp)
  have hnode := node_typedDecoProgram_addr T lo tl hi μ
  unfold typedDecoNode at hnode
  rcases hn : P.node i with _ | p | ⟨j, j'⟩ | j | ⟨h, j⟩ <;> rw [hn] at hnode <;> dsimp only at hnode <;>
    rw [hnode]
  · exact liftUniform_nil ..
  · exact liftUniform_nil ..
  · have h1 : (if j < i then typedAddr j μ else 0) < typedAddr i μ := by
      by_cases hj : j < i
      · rw [ite_eq_left hj]
        exact typedAddr_lt hj μ μ
      · rw [ite_eq_right hj]
        exact typedAddr_pos i μ
    have h2 : (if j' < i then typedAddr j' (wordPerm T.σ ((decoWordBefore P i j).map lo) * μ) else 0) <
        typedAddr i μ := by
      by_cases hj' : j' < i
      · rw [ite_eq_left hj']
        exact typedAddr_lt hj' μ _
      · rw [ite_eq_right hj']
        exact typedAddr_pos i μ
    dsimp only
    rw [dite_eq_left h1, dite_eq_left h2, decoWordBefore_map]
    have hWi : decoNodePerm T lo P i =
        wordPerm T.σ (childLetters lo P i j' true) * wordPerm T.σ (childLetters lo P i j true) := by
      rw [decoNodePerm, (portLetters_cat lo P hn).1, wordPerm_append]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(portLetters_cat lo P hn).2, len_child T lo tl P hmate hdual i j' _ false]
      by_cases hk : (childLetters lo P i j' false).length ≤ k
      · rw [ite_eq_left hk]
        refine child j μ false m _ _ (fun hj => ?_)
        rw [List.take_append, List.take_of_length_le (l := childLetters lo P i j' false) hk, wordPerm_append,
          wordPerm_childLetters_false T lo P hmate, hWi, hP j false hj, hW j hj]
        simp only [Bool.false_eq_true, ↓reduceIte]
        group
      · rw [ite_eq_right hk]
        have hk' : k ≤ (childLetters lo P i j' false).length := by omega
        refine ⟨child j' _ false m k _ (fun hj' => ?_), ?_⟩
        · rw [List.take_append_of_le_length (l₁ := childLetters lo P i j' false) hk', hP j' false hj', hWi,
            hW j' hj']
          simp only [Bool.false_eq_true, ↓reduceIte]
          group
        · rw [permChild]
          refine refChild j μ false m _ (fun hj => ?_)
          rw [List.take_append_of_le_length (l₁ := childLetters lo P i j' false) hk', ← mul_assoc,
            ← wordPerm_append, List.take_append_drop, wordPerm_childLetters_false T lo P hmate, hWi, hW j hj]
          simp only [Bool.false_eq_true, ↓reduceIte]
          group
    · simp only [↓reduceIte]
      rw [(portLetters_cat lo P hn).1, len_child T lo tl P hmate hdual i j μ true]
      by_cases hk : (childLetters lo P i j true).length ≤ k
      · rw [ite_eq_left hk]
        refine child j' _ true m _ _ (fun hj' => ?_)
        rw [List.take_append, List.take_of_length_le (l := childLetters lo P i j true) hk, wordPerm_append,
          hP j' true hj']
        simp only [↓reduceIte]
        group
      · rw [ite_eq_right hk]
        have hk' : k ≤ (childLetters lo P i j true).length := by omega
        refine ⟨child j μ true m k _ (fun hj => ?_), ?_⟩
        · rw [List.take_append_of_le_length (l₁ := childLetters lo P i j true) hk', hP j true hj]
          simp
        · rw [permChild]
          refine refChild j' _ true m _ (fun _ => ?_)
          rw [List.take_append_of_le_length (l₁ := childLetters lo P i j true) hk', ← mul_assoc,
            ← wordPerm_append, List.take_append_drop]
          simp
  · have hc : (if j < i then typedAddr j ((wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ * μ) else 0) <
        typedAddr i μ := by
      by_cases hj : j < i
      · rw [ite_eq_left hj]
        exact typedAddr_lt hj μ _
      · rw [ite_eq_right hj]
        exact typedAddr_pos i μ
    dsimp only
    rw [dite_eq_left hc]
    refine child j _ (!b) m k _ (fun hj => ?_)
    have hWi : decoNodePerm T lo P i = (decoNodePerm T lo P j)⁻¹ := by
      rw [decoNodePerm, portLetters_dual lo P hn true, Bool.not_true, wordPerm_childLetters_false T lo P hmate,
        hW j hj]
    rw [portLetters_dual lo P hn b, hP j (!b) hj]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, hWi]
      rfl
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      congr 1
      exact (mul_inv_cancel_left _ μ).symm
  · have hc : (if j < i then typedAddr j μ else 0) < typedAddr i μ := by
      by_cases hj : j < i
      · rw [ite_eq_left hj]
        exact typedAddr_lt hj μ μ
      · rw [ite_eq_right hj]
        exact typedAddr_pos i μ
    dsimp only
    rw [dite_eq_left hc]
    refine child j μ b _ k _ (fun hj => ?_)
    have hWi : decoNodePerm T lo P i = decoNodePerm T lo P j := by
      rw [decoNodePerm, portLetters_deco lo P hn true, hW j hj]
    rw [portLetters_deco lo P hn b, hP j b hj, hWi]

include hmate hdual hlo hunlo in
/-- **The pruned prefix of every reference of the typed program keeps the lifts of its positions.** -/
theorem liftUniform_refTake_addr (a : ℕ) (m : RT.Perms) (b : Bool) (k : ℕ) :
    LiftUniform T un (typedDecoProgram T lo tl P) DT (refLift T un (typedDecoProgram T lo tl P) DT a b)
      (pruneSel (typedDecoProgram T lo tl P) (DecoSel.refTake (typedDecoProgram T lo tl P) DT a m b k)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pruneSel_refTake_of_len DT (len_typed_zero T lo tl P)]
    exact liftUniform_nil ..
  · rw [← typedAddr_addrLift (H := H) ha, refLift_typedAddr T un lo tl P DT hmate hdual hlo hunlo]
    exact liftUniform_refTake_typed T un lo tl P DT hmate hdual hlo hunlo _ m b k _

include hmate hdual hlo hunlo in
/-- **The pruned suffix of every reference of the typed program keeps the lifts of its positions.** -/
theorem liftUniform_refDrop_addr (a : ℕ) (m : RT.Perms) (b : Bool) (k : ℕ) :
    LiftUniform T un (typedDecoProgram T lo tl P) DT
      (selPerm T un ((DecoSel.den (typedDecoProgram T lo tl P) DT (.ref a m b)).take k) *
        refLift T un (typedDecoProgram T lo tl P) DT a b)
      (pruneSel (typedDecoProgram T lo tl P) (DecoSel.refDrop (typedDecoProgram T lo tl P) DT a m b k)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pruneSel_refDrop_of_len DT (len_typed_zero T lo tl P)]
    exact liftUniform_nil ..
  · rw [← typedAddr_addrLift (H := H) ha, refLift_typedAddr T un lo tl P DT hmate hdual hlo hunlo, selPerm_take,
      letters_den_typedAddr T lo tl P DT hmate hdual hlo, map_un_word T un hunlo]
    exact liftUniform_refDrop_typed T un lo tl P DT hmate hdual hlo hunlo _ m b k _

end TypedProgram

/-! ## The representation -/

section Alg

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

/-- **The selected words at the lifts as typed terms** (Lemma 14.37 at the typed datum; Lemma 14.34): terms over
the program `PT` of the typed datum without the slots of the duplications of COPY, denoting their untyped selected
words; a prefix or a suffix is the pruned cut of the term, a move carries its label to the start lift of every
reference. -/
def liftSelTyped : LiftSelAlg n readers RT.Perms H (T.moveSel readers hreaders) where
  Sel := {τ : DecoSel RT RT.Perms // NoDupRef τ}
  den τ := untypeSel readers un hun (DecoSel.den PT DT τ.1)
  lit s := ⟨.lit (retypeSel T readers hreaders s), trivial⟩
  den_lit s := untypeSel_retypeSel T readers hreaders un hun hunlo s
  take k τ := ⟨pruneSel PT (DecoSel.take PT DT k τ.1), noDupRef_pruneSel PT _ (noDupRef_take PT DT k τ.1 τ.2)⟩
  den_take k τ := by
    show untypeSel readers un hun (DecoSel.den PT DT (pruneSel PT (DecoSel.take PT DT k τ.1))) = _
    rw [den_pruneSel, DecoSel.den_take, untypeSel_take]
  drop k τ := ⟨pruneSel PT (DecoSel.drop PT DT k τ.1), noDupRef_pruneSel PT _ (noDupRef_drop PT DT k τ.1 τ.2)⟩
  den_drop k τ := by
    show untypeSel readers un hun (DecoSel.den PT DT (pruneSel PT (DecoSel.drop PT DT k τ.1))) = _
    rw [den_pruneSel, DecoSel.den_drop, untypeSel_drop]
  cat a b := ⟨.cat a.1 b.1, ⟨a.2, b.2⟩⟩
  den_cat a b := untypeSel_append readers un hun _ _
  move g l τ := ⟨moveTyped T readers hreaders un hun act PT DT g l τ.1,
    noDupRef_moveTyped T readers hreaders un hun act PT DT g l τ.1 τ.2⟩
  den_move g l τ := den_moveTyped T readers hreaders un hun act PT DT hS hcons g τ.1 l τ.2

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

omit [Fintype H] in
/-- The permutation of a selection is the permutation of its untyped letters. -/
theorem selPerm_eq_map (s : SelWord RT) :
    selPerm T un s = wordPerm T.σ ((untypeSel readers un hun s).map Sigma.fst) :=
  selPerm_eq_letters T readers un hun s

end Alg

end SymPlGH.Record.Direct
