module

public import SymPlGH.Paper.Section14PlusDiscGeomSeamSound

/-! # Counting bends and wraps before disc pruning -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {W A : Type}

def strCount (fam : List (Disc W A × List Step)) : ℕ := fam.countP fun e => e.1.str.isSome

def FamSized {κ : Type} (fam : List (Disc W A × List Step)) (es : List (List Step × List W × κ)) : Prop :=
  strCount fam = es.length

theorem strCount_pref {fam : List (Disc W A × List Step)} (f : List Step → List Step) :
    strCount (fam.map fun e => (e.1, f e.2)) = strCount fam := by
  simp [strCount, List.countP_map, Function.comp_def]

theorem famSized_prefE {fam : List (Disc W A × List Step)} {es : List (List Step × List W × OccKey)}
    (h : FamSized fam es) (pre : List Step) :
    FamSized (fam.map fun e => (e.1, pre ++ e.2)) (es.map fun e => (pre ++ e.1, e.2)) := by
  simpa [FamSized, strCount, List.countP_map, Function.comp_def] using h
theorem famSized_append {f₁ f₂ : List (Disc W A × List Step)} {e₁ e₂ : List (List Step × List W × OccKey)}
    (h₁ : FamSized f₁ e₁) (h₂ : FamSized f₂ e₂) : FamSized (f₁ ++ f₂) (e₁ ++ e₂) := by
  simp only [FamSized, strCount, List.countP_append, List.length_append] at *
  rw [h₁, h₂]
theorem famSized_cons_none {d : Disc W A} (hd : d.str = none) {fam : List (Disc W A × List Step)}
    {es : List (List Step × List W × OccKey)} (h : FamSized fam es) : FamSized ((d, []) :: fam) es := by
  simpa [FamSized, strCount, List.countP_cons, hd] using h
theorem famSized_bodyAppend {ba bb : Body W A} {ea eb : List (List Step × List W × OccKey)}
    (ha : FamSized ba.family ea) (hb : FamSized bb.family eb) :
    FamSized (ba.append bb).family (ea ++ eb.map fun e => (tensRs ba.items.length ++ e.1, e.2)) := by
  rw [family_bodyAppend]
  exact famSized_append ha (famSized_prefE hb _)

end SymPlGH.Paper.Section14Composite
