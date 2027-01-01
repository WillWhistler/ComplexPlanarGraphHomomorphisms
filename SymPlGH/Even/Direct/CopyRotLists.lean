module

public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Data.List.Chain
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Cyclic lists: erasing an entry, reading through a map, merging two cycles

See Section 14. The legs of the COPY node of a vertex are the
roots of a list of the black darts at the vertex in which the dart after `i` is `rot (rot i)`, read by
`List.formPerm`. After the cut of a bigon the list at an endpoint is the old list without the deleted corner
(`formPerm_erase_of_ne`); after a vertex cut the lists at the two neighbours merge at the deleted corner
(`formPerm_merge`); in both the surviving darts are renumbered (`formPerm_map_injOn`). A list without repetitions has
form permutation `f` exactly when consecutive entries are successive under `f` and the last entry is sent to the first
(`formPerm_eq_of_isChain`, `isChain_of_formPerm`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- **The form permutation read through a map injective on the list.** -/
theorem formPerm_map_injOn {α β : Type} [DecidableEq α] [DecidableEq β] {l : List α} {f : α → β} (nd : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) {a : α} (ha : a ∈ l) :
    (l.map f).formPerm (f a) = f (l.formPerm a) := by
  have ndm : (l.map f).Nodup := nd.map_on fun x hx y hy h => inj x hx y hy h
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem ha
  have hn' : n < (l.map f).length := by rw [List.length_map]; exact hn
  have e : f l[n] = (l.map f)[n] := (List.getElem_map ..).symm
  rw [e,List.formPerm_apply_getElem _ ndm,List.formPerm_apply_getElem _ nd]
  simp only [List.getElem_map,List.length_map]

/-- **Erasing an entry of a cyclic list**: the entry before it is followed by the entry after it, and every other
entry keeps its successor. -/
theorem formPerm_erase_of_ne {α : Type} [DecidableEq α] {l : List α} (nd : l.Nodup) {a i : α} (ha : a ∈ l)
    (hi : i ∈ l) (ne : i ≠ a) :
    (l.erase a).formPerm i = if l.formPerm i = a then l.formPerm a else l.formPerm i := by
  obtain ⟨P,S,rfl⟩ := List.append_of_mem ha
  have aP : a ∉ P := fun h => (List.nodup_append.mp nd).2.2 a h a List.mem_cons_self rfl
  have er : (P ++ a :: S).erase a = P ++ S := by rw [List.erase_append_right _ aP,List.erase_cons_head]
  have rot : (P ++ a :: S).IsRotated (a :: (S ++ P)) := by
    have := List.isRotated_append (l := P) (l' := a :: S)
    simpa using this
  have rot' : (P ++ S).IsRotated (S ++ P) := List.isRotated_append
  have nd' : (a :: (S ++ P)).Nodup := rot.nodup_iff.mp nd
  have ndE : (P ++ S).Nodup := by rw [← er]; exact nd.erase a
  have hi' : i ∈ S ++ P := by
    rcases List.mem_append.mp hi with h | h
    · exact List.mem_append_right _ h
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h ne
      · exact List.mem_append_left _ h
  rw [er,List.formPerm_eq_of_isRotated ndE rot',List.formPerm_eq_of_isRotated nd rot]
  generalize S ++ P = t at nd' hi' ⊢
  match t, nd', hi' with
  | [], _, h => exact absurd h List.not_mem_nil
  | t₁ :: rest, nd', hi' =>
      have hy : (t₁ :: rest).formPerm i ∈ t₁ :: rest := List.formPerm_apply_mem_of_mem hi'
      have ya : (t₁ :: rest).formPerm i ≠ a := fun h => (List.nodup_cons.mp nd').1 (h ▸ hy)
      have head : (a :: t₁ :: rest).formPerm a = t₁ := List.formPerm_apply_head _ _ _ nd'
      have step : (a :: t₁ :: rest).formPerm i = Equiv.swap a t₁ ((t₁ :: rest).formPerm i) := by
        rw [List.formPerm_cons_cons]; rfl
      rw [head,step]
      by_cases hy1 : (t₁ :: rest).formPerm i = t₁
      · rw [hy1,Equiv.swap_apply_right]
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne ya hy1]
        simp [ya]

/-- **A list without repetitions whose consecutive entries are successive under `f`**, the last entry being sent to
the first, has form permutation `f` on its entries. -/
theorem formPerm_eq_of_isChain {α : Type} [DecidableEq α] {l : List α} (nd : l.Nodup) {f : α → α}
    (ch : l.IsChain fun u v => f u = v) (wrap : ∀ h : l ≠ [], f (l.getLast h) = l.head h) :
    ∀ i ∈ l, l.formPerm i = f i := by
  intro i hi
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hi
  by_cases h : n + 1 < l.length
  · rw [List.formPerm_apply_lt_getElem _ nd _ h]
    exact (ch.getElem n h).symm
  · have ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have last : l[n] = l.getLast ne := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [last,List.formPerm_apply_getLast,wrap ne]
    rfl

/-- **Conversely**, the form permutation of a list without repetitions sends each entry to the next one and the last
entry to the first. -/
theorem isChain_of_formPerm {α : Type} [DecidableEq α] {l : List α} (nd : l.Nodup) {f : α → α}
    (h : ∀ i ∈ l, l.formPerm i = f i) :
    (l.IsChain fun u v => f u = v) ∧ ∀ hl : l ≠ [], f (l.getLast hl) = l.head hl := by
  refine ⟨List.isChain_iff_getElem.mpr fun n hn => ?_,fun hl => ?_⟩
  · rw [← h _ (List.getElem_mem _),List.formPerm_apply_lt_getElem _ nd _ hn]
  · rw [← h _ (List.getLast_mem hl)]
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil hl
    exact List.formPerm_apply_getLast x xs

/-- **Two cycles merged at a seam**: let `a :: A` and `b :: B` be cycles of `F`. The list `a :: (A ++ B)`, without
repetitions, is a cycle of `G` when `G` agrees with `F` inside both cycles, sends the entry of `a :: A` before `a` to
the entry of `B` after `b` (to `a` itself when `B` is empty), and sends the entry of `B` before `b` to `a`. -/
theorem formPerm_merge {α : Type} [DecidableEq α] {a b : α} {A B : List α} {F G : α → α}
    (nd : (a :: (A ++ B)).Nodup) (ndB : (b :: B).Nodup)
    (hA : ∀ o ∈ a :: A, (a :: A).formPerm o = F o) (hB : ∀ o ∈ b :: B, (b :: B).formPerm o = F o)
    (gA : ∀ o ∈ a :: A, F o ≠ a → G o = F o) (gA' : ∀ o ∈ a :: A, F o = a → G o = B.headD a)
    (gB : ∀ o ∈ B, F o ≠ b → G o = F o) (gB' : ∀ o ∈ B, F o = b → G o = a) :
    ∀ o ∈ a :: (A ++ B), (a :: (A ++ B)).formPerm o = G o := by
  have ndA : (a :: A).Nodup := by
    have := nd.sublist (List.Sublist.cons_cons a (List.sublist_append_left A B))
    exact this
  obtain ⟨chA,wrapA⟩ := isChain_of_formPerm ndA hA
  obtain ⟨chB,wrapB⟩ := isChain_of_formPerm ndB hB
  have aA : a ∉ A := (List.nodup_cons.mp ndA).1
  have bB : b ∉ B := (List.nodup_cons.mp ndB).1
  -- the chain of `G` on `a :: A`
  have cA : (a :: A).IsChain fun u v => G u = v := by
    refine chA.imp_of_mem_tail_imp fun u v hu hv huv => ?_
    have vA : v ∈ A := hv
    rw [gA u hu (fun h => aA (by rw [← huv,h] at vA; exact vA)),huv]
  -- the chain of `G` on `B`
  have cB : B.IsChain fun u v => G u = v := by
    have tl : B.IsChain fun u v => F u = v := chB.tail
    refine tl.imp_of_mem_tail_imp fun u v hu hv huv => ?_
    have vB : v ∈ B := List.mem_of_mem_tail hv
    rw [gB u hu (fun h => bB (by rw [← huv,h] at vB; exact vB)),huv]
  have lastA : F ((a :: A).getLast (List.cons_ne_nil _ _)) = a := wrapA (List.cons_ne_nil _ _)
  refine formPerm_eq_of_isChain nd ?_ ?_
  · have e : a :: (A ++ B) = (a :: A) ++ B := rfl
    rw [e]
    refine List.IsChain.append cA cB fun x hx y hy => ?_
    have hx' : x = (a :: A).getLast (List.cons_ne_nil _ _) := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hx
      exact (Option.some.inj hx).symm
    have xA : x ∈ a :: A := by rw [hx']; exact List.getLast_mem _
    have Fx : F x = a := by rw [hx']; exact lastA
    rw [gA' x xA Fx]
    cases B with
    | nil => exact absurd hy (by simp)
    | cons y' B' =>
        simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at hy
        rw [← hy]
        rfl
  · intro hne
    by_cases hBn : B = []
    · subst hBn
      have : (a :: (A ++ [])).getLast hne = (a :: A).getLast (List.cons_ne_nil _ _) := by
        simp only [List.append_nil]
      rw [this,gA' _ (List.getLast_mem _) lastA]
      rfl
    · have gl : (a :: (A ++ B)).getLast hne = B.getLast hBn :=
        List.getLast_append_of_ne_nil (l := a :: A) hne hBn
      have lb : (b :: B).getLast (List.cons_ne_nil _ _) = B.getLast hBn := List.getLast_cons hBn
      have Fl : F (B.getLast hBn) = b := by rw [← lb]; exact wrapB (List.cons_ne_nil _ _)
      rw [gl,gB' _ (List.getLast_mem hBn) Fl]
      rfl

end SymPlGH.Record.Direct
