module

public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Pairwise
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Pairwise
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The first exit of a path (Section 14.10, Lemma 14.47; Lemma 14.23)

A vertex joined by a chain of a relation to a vertex of a set `Sd` (the seeds) is joined to a seed by a path without
repeated vertices that meets `Sd` only at its end (`first_exit`): cut the path at its first seed and remove its loops.
Every edge of such a path has an end outside `Sd`; so when every edge with both ends outside the good edges has both
ends among the seeds, the path uses good edges only (`first_exit_good`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

section FirstExit

variable {α : Type} (R : α → α → Prop) (Sd : α → Prop)

/-- **A path to a first seed**: from `x`, without repeated vertices, along `R`, ending at a seed and meeting no seed
before. -/
def SeedPath (x : α) (l : List α) : Prop :=
  (x :: l).Nodup ∧ (x :: l).IsChain R ∧ Sd ((x :: l).getLast?.getD x) ∧
    ∀ v ∈ (x :: l).dropLast, ¬ Sd v

theorem seedPath_suffix {x : α} {a b : List α} (h : SeedPath R Sd x (a ++ b)) {y : α} (hb : b = y :: b.tail) :
    SeedPath R Sd y b.tail := by
  obtain ⟨hnd, hch, hlast, hpre⟩ := h
  have e : x :: (a ++ b) = (x :: a) ++ (y :: b.tail) := by rw [← hb]; rfl
  rw [e] at hnd hch hlast hpre
  refine ⟨hnd.sublist (List.sublist_append_right _ _), hch.right_of_append, ?_, ?_⟩
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    simpa [List.getLast?_cons] using hlast
  · intro v hv
    apply hpre v
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
    exact List.mem_append_right _ hv

/-- **The first exit**: a vertex joined to a seed is joined to a first seed by a path without repeated vertices. -/
theorem first_exit {x r : α} (h : Relation.ReflTransGen R x r) (hr : Sd r) : ∃ l, SeedPath R Sd x l := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, List.isChain_singleton _, by simpa using hr, by simp⟩
  | @head x u hxu _ ih =>
      obtain ⟨l, hl⟩ := ih
      by_cases hx : Sd x
      · exact ⟨[], by simp, List.isChain_singleton _, by simpa using hx, by simp⟩
      by_cases hm : x ∈ u :: l
      · obtain ⟨a, b, hab⟩ := List.append_of_mem hm
        have h' : SeedPath R Sd u ((u :: l).tail) := hl
        have hsplit : u :: l = a ++ (x :: b) := hab
        rcases a with _ | ⟨a0, a⟩
        · simp only [List.nil_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, rfl⟩ := hsplit
          exact ⟨l, hl⟩
        · simp only [List.cons_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, rfl⟩ := hsplit
          exact ⟨b, seedPath_suffix R Sd hl (b := x :: b) rfl⟩
      · obtain ⟨hnd, hch, hlast, hpre⟩ := hl
        refine ⟨u :: l, List.nodup_cons.mpr ⟨hm, hnd⟩, List.isChain_cons_cons.mpr ⟨hxu, hch⟩, ?_, ?_⟩
        · simpa [List.getLast?_cons] using hlast
        · intro v hv
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact hx
          · exact hpre v hv

/-- **A first-exit path uses good edges only**, when every edge that is not good has both ends among the seeds. -/
theorem first_exit_good (G : α → α → Prop) (hG : ∀ a b, R a b → ¬ G a b → Sd a ∧ Sd b) {x : α} {l : List α}
    (h : SeedPath R Sd x l) : (x :: l).IsChain G := by
  obtain ⟨-, hch, -, hpre⟩ := h
  induction l generalizing x with
  | nil => exact List.isChain_singleton _
  | cons y l ih =>
      obtain ⟨hxy, hch'⟩ := List.isChain_cons_cons.mp hch
      have hxS : ¬ Sd x := hpre x (by simp)
      refine List.isChain_cons_cons.mpr ⟨?_, ih hch' fun v hv => hpre v ?_⟩
      · by_contra hg; exact hxS (hG x y hxy hg).1
      · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hv

theorem reflTransGen_or_symm {J : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen (fun a b => J a b ∨ J b a) x y) :
    Relation.ReflTransGen (fun a b => J a b ∨ J b a) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- A chain of a relation and its converse, from an equivalence chain. -/
theorem reflTransGen_of_eqvGen {J : α → α → Prop} {x y : α} (h : Relation.EqvGen J x y) :
    Relation.ReflTransGen (fun a b => J a b ∨ J b a) x y := by
  induction h with
  | rel a b h => exact Relation.ReflTransGen.single (Or.inl h)
  | refl => exact Relation.ReflTransGen.refl
  | symm a b _ ih => exact reflTransGen_or_symm ih
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end FirstExit

end SymPlGH.Paper.Section14Record
