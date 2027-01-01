module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnAlg

/-!
# Two turn tuples at the values agree at slots of one value (Section 14.10, Lemma 14.47; Lemma 14.37)

A turn tuple at the values of the group words at the kinds of its coordinates (`TurnValuesAtK`) carries at a
coordinate the reader of the letter of the coordinate whose principal slot is the image of the slot of the start of
its label under the value of the coordinate. So two such tuples carry one value at two coordinates of one letter, one
value, and labels of one reader kind and one value in the tuples (`turnEq_of_turnValuesAtK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {d : ℕ}

/-- **Two turn tuples at the values agree at two coordinates of one letter, one value and labels of one start**:
two coordinates without explicit letter, of one letter of the coordinate, of one value, whose labels have one reader
kind and one value in their tuples, carry one value. -/
theorem turnEq_of_turnValuesAtK {refOK refOK' : ℕ → Prop} {kind kind' : ℕ → LabShape RT.letters}
    {wc ps wc' ps' : List ℕ} {sv sv' : ℕ → ℕ} {V V' : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit lit' : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} {y y' t t' : List (Fin d)}
    (hK : TurnValuesAtK refOK kind wc ps sv V lit y t) (hK' : TurnValuesAtK refOK' kind' wc' ps' sv' V' lit' y' t')
    {m m' : ℕ} (hm : m < wc.length) (hm' : m' < wc'.length) (hx : kind wc[m] = kind' wc'[m'])
    (hl : lit m = none) (hl' : lit' m' = none) (hr : refOK m) (hr' : refOK' m') (hV : V m = V' m')
    (hxs : kind (ps.getD (sv m) 0) = kind' (ps'.getD (sv' m') 0))
    (hy : (y[sv m]?).map Fin.val = (y'[sv' m']?).map Fin.val) : TurnEq t t' m m' := by
  obtain ⟨u, x, i, hu, hkx, hui, -, hS⟩ := hK.2 m hm
  obtain ⟨u', x', i', hu', hkx', hui', -, hS'⟩ := hK'.2 m' hm'
  obtain ⟨xs, is, hk, hyv, hsl⟩ := hS hl hr
  obtain ⟨xs', is', hk', hyv', hsl'⟩ := hS' hl' hr'
  have ex : x = x' := by
    have := hkx.symm.trans (hx.trans hkx')
    cases this; rfl
  subst ex
  have exs : xs = xs' := by
    have := hk.symm.trans (hxs.trans hk')
    cases this; rfl
  subst exs
  have eis : is = is' := by
    apply Fin.ext
    have := hyv.symm.trans (hy.trans hyv')
    simpa using this
  subst eis
  rw [hV] at hsl
  have hsl2 := hsl.trans hsl'.symm
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hsl2
  have hii : i = i' := by
    apply Fin.ext
    have := congrArg Fin.val hsl2
    simpa [RecordDatum.readerSlot_val] using this
  subst hii
  have huu : u = u' := Fin.ext (hui.trans hui'.symm)
  subst huu
  exact ⟨u, hu, hu'⟩

/-- **Two turn tuples at the values agree at two coordinates of one value and labels of one start** (with principal
readers the slot of a coordinate is fixed by its value and the start of its label, whatever its letter). -/
theorem turnEq_of_turnValuesAt {refOK refOK' : ℕ → Prop} {kind kind' : ℕ → LabShape RT.letters}
    {wc ps wc' ps' : List ℕ} {sv sv' : ℕ → ℕ} {V V' : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit lit' : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} {y y' t t' : List (Fin d)}
    (hK : TurnValuesAt refOK kind wc ps sv V lit y t) (hK' : TurnValuesAt refOK' kind' wc' ps' sv' V' lit' y' t')
    {m m' : ℕ} (hm : m < wc.length) (hm' : m' < wc'.length)
    (hl : lit m = none) (hl' : lit' m' = none) (hr : refOK m) (hr' : refOK' m') (hV : V m = V' m')
    (hxs : kind (ps.getD (sv m) 0) = kind' (ps'.getD (sv' m') 0))
    (hy : (y[sv m]?).map Fin.val = (y'[sv' m']?).map Fin.val) : TurnEq t t' m m' := by
  obtain ⟨u, x, i, hu, hui, -, hS⟩ := hK.2 m hm
  obtain ⟨u', x', i', hu', hui', -, hS'⟩ := hK'.2 m' hm'
  obtain ⟨xs, is, hk, hyv, hsl⟩ := hS hl hr
  obtain ⟨xs', is', hk', hyv', hsl'⟩ := hS' hl' hr'
  have exs : xs = xs' := by
    have := hk.symm.trans (hxs.trans hk')
    cases this; rfl
  subst exs
  have eis : is = is' := by
    apply Fin.ext
    have := hyv.symm.trans (hy.trans hyv')
    simpa using this
  subst eis
  rw [hV] at hsl
  have hsl2 := hsl.trans hsl'.symm
  have h2 : ((RT.readerSlot x i : ℕ)) = (RT.readerSlot x' i' : ℕ) := by
    have := congrArg (fun p : Σ s, Fin (RT.slots s) => (p.2 : ℕ)) hsl2
    simpa using this
  simp only [RecordDatum.readerSlot_val] at h2
  have huu : u = u' := Fin.ext (by omega)
  subst huu
  exact ⟨u, hu, hu'⟩

end SymPlGH.Paper.Section14Record
