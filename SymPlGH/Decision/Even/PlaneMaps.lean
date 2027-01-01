module

public import SymPlGH.Even.Direct.JunctionNatural
public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Even.Direct.RecordAnchoredClass

/-!
# Plane maps on words of letters

Theorem 42.1 (in every region the old content supplies an allowed state `b` on the
inputs at that boundary by planar composition) and Lemma 43.1 (each diagram is a finite
expression in the listed maps, identities, composition, tensor and adjoint), at the level of the
replay drawings: a state on a word of letters is a function of the index lists of the word (only its
values on valid lists matter).

A family of states is **plane** (`PlaneMaps`) when it contains zero, the unit on the empty word and
the coordinate cup of every word, and is closed under juxtaposition, rotation of the word by a block
and the cap of a word with its dual at any position. These are the operations of a plane diagram
on a disk whose boundary carries the state.

* `PlaneMaps.insert`: juxtaposition at any position of the word.
* `PlaneMaps.cast`: transport along an equality of words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **Plane maps** on words of letters of dimensions `dim`. -/
structure PlaneMaps (dim : ℕ → ℕ) (K : Type) [CommRing K] where
  /-- Membership of a state on a word. -/
  mem : Word → (List ℕ → K) → Prop
  ext : ∀ {w : Word} {t t' : List ℕ → K}, mem w t → (∀ l, Valid dim w l → t l = t' l) → mem w t'
  zero : ∀ w, mem w fun _ => 0
  unit : mem [] fun _ => 1
  juxt : ∀ {u v : Word} {t s : List ℕ → K}, mem u t → mem v s →
    mem (u ++ v) fun l => t (l.take u.length) * s (l.drop u.length)
  rot : ∀ {u v : Word} {t : List ℕ → K}, mem (u ++ v) t →
    mem (v ++ u) fun l => t (l.drop v.length ++ l.take v.length)
  cup : ∀ Y : Word, mem (Y ++ WordNode.dualWord Y) fun l =>
    if l.drop Y.length = (l.take Y.length).reverse then 1 else 0
  cap : ∀ {u Y v : Word} {t : List ℕ → K}, mem (u ++ Y ++ WordNode.dualWord Y ++ v) t →
    mem (u ++ v) fun l => sumOver dim Y fun a => t (l.take u.length ++ a ++ a.reverse ++ l.drop u.length)

namespace PlaneMaps

variable {dim : ℕ → ℕ} {K : Type} [CommRing K] (S : PlaneMaps dim K)

/-- Membership of a state in a plane space is invariant under rewriting the word by an equality. -/
theorem cast {w w' : Word} {t : List ℕ → K} (h : S.mem w t) (e : w = w') : S.mem w' t := e ▸ h

/-- A valid assignment of `U ++ Y ++ V` splits into three parts of the lengths of `U`, `Y` and `V`. -/
theorem valid_split3 {U Y V : Word} {l : List ℕ} (h : Valid dim (U ++ Y ++ V) l) :
    ∃ a b c, l = a ++ b ++ c ∧ a.length = U.length ∧ b.length = Y.length ∧ c.length = V.length := by
  have hl : l.length = U.length + Y.length + V.length := by
    rw [h.length_eq.symm]; simp [Nat.add_assoc]
  refine ⟨l.take U.length, (l.drop U.length).take Y.length, l.drop (U.length + Y.length), ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · simp; omega
  · simp; omega
  · simp; omega

/-- **Juxtaposition at any position** of the word. -/
theorem insert {U V Y : Word} {t s : List ℕ → K} (ht : S.mem (U ++ V) t) (hs : S.mem Y s) :
    S.mem (U ++ Y ++ V) fun l =>
      t (l.take U.length ++ l.drop (U.length + Y.length)) * s ((l.drop U.length).take Y.length) := by
  have h1 := S.rot ht
  have h2 := S.juxt hs h1
  have h3 := S.rot (u := Y ++ V) (v := U) (S.cast h2 (by simp))
  refine S.ext (S.cast h3 (by simp)) fun l hl => ?_
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := valid_split3 hl
  have e1 : (a ++ b ++ c).drop U.length = b ++ c := by rw [List.append_assoc]; exact List.drop_left' ha
  have e2 : (a ++ b ++ c).take U.length = a := by rw [List.append_assoc]; exact List.take_left' ha
  have e3 : (b ++ c ++ a).take Y.length = b := by rw [List.append_assoc]; exact List.take_left' hb
  have e4 : (b ++ c ++ a).drop Y.length = c ++ a := by rw [List.append_assoc]; exact List.drop_left' hb
  have e5 : (c ++ a).drop V.length = a := List.drop_left' hc
  have e6 : (c ++ a).take V.length = c := List.take_left' hc
  have e7 : (a ++ b ++ c).drop (U.length + Y.length) = c := by
    rw [show U.length + Y.length = (a ++ b).length by simp [ha, hb]]; exact List.drop_left' rfl
  have e8 : (b ++ c).take Y.length = b := List.take_left' hb
  simp only [e1, e2, e3, e4, e5, e6, e7, e8]
  exact mul_comm _ _

/-- The state inserted at position `n` with `m` letters. -/
def insertF (n m : ℕ) (t s : List ℕ → K) (l : List ℕ) : K :=
  t (l.take n ++ l.drop (n + m)) * s ((l.drop n).take m)

/-- The inserted state at `a ++ b ++ c` is `t (a ++ c) · s b`. -/
theorem insertF_apply (t s : List ℕ → K) (a b c : List ℕ) {n m : ℕ} (ha : a.length = n)
    (hb : b.length = m) : insertF n m t s (a ++ b ++ c) = t (a ++ c) * s b := by
  subst ha hb
  unfold insertF
  rw [List.append_assoc, List.take_left' rfl, List.drop_left' rfl, List.take_left' rfl,
    show a.length + b.length = (a ++ b).length by simp, ← List.append_assoc, List.drop_left' rfl]

/-- Inserting a member of the plane space on `Y` into a member on `U ++ V` gives a member on `U ++
    Y ++ V`. -/
theorem insert' {U V Y : Word} {t s : List ℕ → K} (ht : S.mem (U ++ V) t) (hs : S.mem Y s) :
    S.mem (U ++ Y ++ V) (insertF U.length Y.length t s) :=
  S.insert ht hs

end PlaneMaps

end SymPlGH.Decision.Even
