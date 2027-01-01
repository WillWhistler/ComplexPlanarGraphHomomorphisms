module

public import SymPlGH.Even.Direct.MergeStep
public import SymPlGH.Even.Direct.RecordInterface

/-!
# Drawings that agree up to the order of their lists

Lemma 14.23 (the macro drawing is a plane graph with
its word program; the order in which its nodes and ribbons are listed carries no information). Two
drawings with the same word program whose ribbon lists and node lists are permutations of each other
(`Macro.Same`) have the same value, the same ribbon words and the same well-formedness. A region
replacement (`Macro.replaceRegion`) of a drawing whose nodes are listed as the region followed by the
other nodes is, up to order, the other nodes followed by the new region
(`Macro.replaceRegion_same`). This lets a writer that is a chain of region replacements be followed on
explicit lists.

* `Macro.Same`, `Macro.Same.macroWord`, `Macro.Same.macroDenote`, `Macro.Same.wellFormed`.
* `Macro.Same.replaceRegion`, `Macro.Same.rename`.
* `Macro.replaceRegion_same`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Two drawings with the same word program whose ribbon lists and node lists agree up to order. -/
def Macro.Same (m m' : Macro) : Prop := m.1 = m'.1 ∧ m.2.1.Perm m'.2.1 ∧ m.2.2.Perm m'.2.2

/-- Every drawing is the same as itself. -/
theorem Macro.Same.refl (m : Macro) : m.Same m := ⟨rfl,List.Perm.refl _,List.Perm.refl _⟩

/-- Being the same drawing is symmetric. -/
theorem Macro.Same.symm {m m' : Macro} (h : m.Same m') : m'.Same m := ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

/-- Being the same drawing is transitive. -/
theorem Macro.Same.trans {m m' m'' : Macro} (h : m.Same m') (h' : m'.Same m'') : m.Same m'' :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.trans h'.2.2⟩

/-- Lookup gives the same result in permuted tables with distinct keys. -/
theorem lookup_perm {l l' : List (ℕ × ℕ)} (p : l.Perm l') (nd : (l.map Prod.fst).Nodup) (e : ℕ) :
    l.lookup e = l'.lookup e := by
  by_cases h : e ∈ l.map Prod.fst
  · obtain ⟨⟨e',a⟩,hm,rfl⟩ := List.mem_map.mp h
    rw [lookup_of_mem_nodup l nd _ a hm,
      lookup_of_mem_nodup l' ((p.map Prod.fst).nodup_iff.mp nd) _ a (p.subset hm)]
  · rw [lookup_eq_none_of_not_mem l e h,
      lookup_eq_none_of_not_mem l' e fun h' => h ((p.map Prod.fst).symm.subset h')]

/-- The same drawings have permuted ribbon names. -/
theorem Macro.Same.names {m m' : Macro} (h : m.Same m') : (m.2.1.map Prod.fst).Perm (m'.2.1.map Prod.fst) :=
  h.2.1.map Prod.fst

/-- The same drawings have the same ribbon words. -/
theorem Macro.Same.macroWord {m m' : Macro} (h : m.Same m') (nd : (m.2.1.map Prod.fst).Nodup) (e : ℕ) :
    macroWord m e = macroWord m' e := by
  unfold SymPlGH.Record.Direct.macroWord
  rw [h.1,lookup_perm h.2.1 nd e]

/-- The same drawings have the same denotation. -/
theorem Macro.Same.macroDenote {K : Type} [CommRing K] (A : Alphabet K) {m m' : Macro} (h : m.Same m')
    (nd : (m.2.1.map Prod.fst).Nodup) : macroDenote A m = macroDenote A m' := by
  unfold SymPlGH.Record.Direct.macroDenote netValue
  have words : SymPlGH.Record.Direct.macroWord m = SymPlGH.Record.Direct.macroWord m' := funext (h.macroWord nd)
  rw [sumCol_perm A.dim (SymPlGH.Record.Direct.macroWord m) h.names nd,words,h.1]
  congr 1
  funext c
  exact (h.2.2.map _).prod_eq

/-- A drawing the same as a well-formed drawing is well formed. -/
theorem Macro.Same.wellFormed {m m' : Macro} (h : m.Same m') (wf : m.WellFormed) : m'.WellFormed := by
  have names : (m.2.1.map Prod.fst).Perm (m'.2.1.map Prod.fst) := h.names
  refine ⟨names.nodup_iff.mp wf.names,fun v hv port hp => names.subset (wf.ports v (h.2.2.symm.subset hv) port hp),
    fun e he => ?_,fun r hr => ?_,fun v hv recipe hr => ?_⟩
  · rw [← (h.2.2.flatMap_right fun v : MacroVertex => v.2.map Prod.fst).count_eq e]
    exact wf.twice e (names.symm.subset he)
  · rw [← h.1]
    exact wf.addresses r (h.2.1.symm.subset hr)
  · rw [← h.1]
    exact wf.recipes v (h.2.2.symm.subset hv) recipe hr

/-- Erasing commutes with permutations. -/
theorem eraseAll_perm {α : Type} [DecidableEq α] : ∀ (R : List α) {l l' : List α}, l.Perm l' →
    (eraseAll l R).Perm (eraseAll l' R)
  | [], _, _, p => p
  | r :: R, _, _, p => eraseAll_perm R (p.erase r)

/-- Erasing `R` from `R ++ X` gives `X`. -/
theorem eraseAll_append_left {α : Type} [DecidableEq α] : ∀ (R X : List α), eraseAll (R ++ X) R = X
  | [], _ => rfl
  | r :: R, X => by
      simp only [List.cons_append,eraseAll,List.erase_cons_head]
      exact eraseAll_append_left R X

/-- Replacing a region preserves being the same drawing. -/
theorem Macro.Same.replaceRegion {m m' : Macro} (h : m.Same m') (R R' : List MacroVertex) (I : List ℕ)
    (fresh : List (ℕ × ℕ)) : (m.replaceRegion R R' I fresh).Same (m'.replaceRegion R R' I fresh) :=
  ⟨h.1,(h.2.1.filter _).append_right _,(eraseAll_perm R h.2.2).append_right _⟩

/-- Renaming preserves being the same drawing. -/
theorem Macro.Same.rename {m m' : Macro} (h : m.Same m') (σ : ℕ → ℕ) : (m.rename σ).Same (m'.rename σ) :=
  ⟨h.1,h.2.1.map _,h.2.2.map _⟩

end SymPlGH.Record.Direct
