module

public import SymPlGH.Even.Direct.RegionDissolve
public import SymPlGH.Even.Direct.MergeWell

/-!
# Port labels and the order of the nodes

See Lemma 14.23. Planarity does not see the order of the nodes of a drawing
(`Macro.isPlanar_of_perm`). The canonical labels of a list of nodes split along an
append (`labelRows_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- Lists with equal images under `f` and `g` are pointwise related. -/
theorem rowNames_forall₂_of_map_eq {A B C : Type} (f : A → C) (g : B → C) :
    ∀ (as : List A) (bs : List B), as.map f = bs.map g → List.Forall₂ (fun b a => f a = g b) bs as
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      simp only [List.map_cons,List.cons.injEq] at h
      exact List.Forall₂.cons h.1 (rowNames_forall₂_of_map_eq f g as bs h.2)

/-- Pointwise related lists have equal images. -/
theorem rowNames_map_eq_of_forall₂ {A B C : Type} (f : A → C) (g : B → C) :
    ∀ (bs : List B) (as : List A), List.Forall₂ (fun b a => f a = g b) bs as → as.map f = bs.map g
  | [], [], _ => rfl
  | b :: bs, a :: as, List.Forall₂.cons h t => by
      simp only [List.map_cons,h,rowNames_map_eq_of_forall₂ f g bs as t]

/-- **Planarity does not see the order of the nodes**: a drawing whose nodes are a permutation of the nodes of a
plane drawing with port labels is plane. -/
theorem Macro.isPlanar_of_perm {m m' : Macro} {lab : List (List (ℕ × Bool))} (h : m.PortLabels lab)
    (hp : m'.2.2.Perm m.2.2) (planar : m.toMap.IsPlanar) :
    ∃ lab', lab'.Perm lab ∧ m'.PortLabels lab' ∧ m'.toMap.IsPlanar := by
  have f₂ := rowNames_forall₂_of_map_eq (List.map Prod.fst) (fun v : MacroVertex => v.2.map Prod.fst) lab m.2.2 h.names
  obtain ⟨lab',f',hperm⟩ := List.perm_comp_forall₂ hp f₂
  have names' : lab'.map (List.map Prod.fst) = m'.2.2.map fun v => v.2.map Prod.fst :=
    rowNames_map_eq_of_forall₂ (List.map Prod.fst) (fun v : MacroVertex => v.2.map Prod.fst) m'.2.2 lab' f'
  have pl : m'.PortLabels lab' := ⟨names',(hperm.flatten.nodup_iff).mpr h.nodup,fun r b hrb =>
    hperm.flatten.symm.subset (h.mate r b (hperm.flatten.subset hrb))⟩
  refine ⟨lab',hperm,pl,(m'.isPlanar_iff_rowsPlanar pl).mpr ?_⟩
  exact ((m.isPlanar_iff_rowsPlanar h).mp planar).perm hperm.symm

end SymPlGH.Record.Direct
