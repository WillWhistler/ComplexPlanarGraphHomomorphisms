module

public import SymPlGH.Evaluation.Odd.Record.FamilySteps
public import SymPlGH.Core.ListTakeDrop

/-!
# The original positions of the caps of a cap system

Lemma 15.23 (each next arc joins consecutive remaining positions, and after `j` caps the removed arcs have no
remaining position strictly inside them), Lemma 15.17 (the transport of the supports through a piece).

The positions of the original word still present after the first caps of a cap system are listed in increasing order;
a cap on the current word `A M D` removes the middle sublist of the length of `M`, the original positions it closes,
and the two remaining sublists are concatenated (`CapNest`; these are the two list operations of `capVertices`). The
remaining positions are increasing (`CapNest.sorted`), and together with the closed positions they are each position
of the word once (`CapNest.perm`).

The member reached before a remaining position is read off the current word: through a consumed block at whose start
the transport returns to the member reached, the member reached before any later position is unchanged
(`trm_take_step`, by `VerFamily.trm_append`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-! ### The remaining positions after caps -/

/-- **The positions remaining after caps** (for Lemma 15.23): from the positions `0, …, n - 1` of a word, each cap
removes the consecutive sublist of the remaining positions `P` of length `M` after the first `L`, its closed positions,
and keeps the two remaining sublists in order; `CapNest n Es P` says that removing the blocks `Es` in turn leaves
`P`. -/
inductive CapNest (n : ℕ) : List (List ℕ) → List ℕ → Prop
  | nil : CapNest n [] (List.range n)
  | snoc {Es : List (List ℕ)} {P : List ℕ} (L M : ℕ) :
      CapNest n Es P → CapNest n (Es ++ [(P.drop L).take M]) (P.take L ++ P.drop (L + M))

/-- A list is its first `L` entries, the next `M` entries and the rest. -/
theorem take_append_take_drop (P : List ℕ) (L M : ℕ) :
    P = P.take L ++ (P.drop L).take M ++ P.drop (L + M) :=
  (SymPlGH.Core.take_append_take_drop P L M).symm

/-- Removing a middle sublist leaves a sublist. -/
theorem take_append_drop_sublist (P : List ℕ) (L M : ℕ) : (P.take L ++ P.drop (L + M)).Sublist P := by
  conv_rhs => rw [← List.take_append_drop L P]
  refine List.Sublist.append (List.Sublist.refl _) ?_
  rw [← List.drop_drop]
  exact List.drop_sublist _ _

/-- **The remaining positions are increasing.** -/
theorem CapNest.sorted {n : ℕ} {Es : List (List ℕ)} {P : List ℕ} (h : CapNest n Es P) : P.Pairwise (· < ·) := by
  induction h with
  | nil => exact List.pairwise_lt_range
  | snoc L M _ ih => exact ih.sublist (take_append_drop_sublist _ L M)

/-- **The closed and the remaining positions are each position of the word once.** -/
theorem CapNest.perm {n : ℕ} {Es : List (List ℕ)} {P : List ℕ} (h : CapNest n Es P) :
    (Es.flatten ++ P).Perm (List.range n) := by
  induction h with
  | nil => simp
  | @snoc Es P L M _ ih =>
    refine List.Perm.trans ?_ ih
    rw [List.flatten_append, List.flatten_singleton, List.append_assoc]
    refine List.Perm.append_left _ ?_
    conv_rhs => rw [take_append_take_drop P L M]
    rw [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- The remaining positions are positions of the word. -/
theorem CapNest.lt {n : ℕ} {Es : List (List ℕ)} {P : List ℕ} (h : CapNest n Es P) : ∀ q ∈ P, q < n := fun _ hq =>
  List.mem_range.mp (h.perm.subset (List.mem_append_right _ hq))

/-- The closed and the remaining positions do not repeat. -/
theorem CapNest.nodup {n : ℕ} {Es : List (List ℕ)} {P : List ℕ} (h : CapNest n Es P) : (Es.flatten ++ P).Nodup :=
  h.perm.nodup_iff.mpr List.nodup_range

/-- **A position of the word is closed or remaining, not both.** -/
theorem CapNest.not_mem_flatten_iff {n : ℕ} {Es : List (List ℕ)} {P : List ℕ} (h : CapNest n Es P) {q : ℕ}
    (hq : q < n) : q ∉ Es.flatten ↔ q ∈ P := by
  have hmem : q ∈ Es.flatten ++ P := h.perm.symm.subset (List.mem_range.mpr hq)
  constructor
  · intro hn
    rcases List.mem_append.mp hmem with h1 | h1
    · exact absurd h1 hn
    · exact h1
  · intro hP hE
    exact List.disjoint_of_nodup_append h.nodup hE hP

/-! ### The words and the members before the remaining positions -/

/-- **The pieces at the positions of a removed middle sublist**: when the pieces at the positions `orig` are the
word `Wl Um Wr`, the pieces at the middle sublist of the length of `Um` after the first `|Wl|` are `Um`, and those at
the remaining positions are `Wl Wr`. -/
theorem map_getElem?_split {α : Type} (U₀ : List α) (orig : List ℕ) (Wl Um Wr : List α)
    (h : orig.map (fun q => U₀[q]?) = (Wl ++ Um ++ Wr).map some) :
    ((orig.drop Wl.length).take Um.length).map (fun q => U₀[q]?) = Um.map some ∧
      (orig.take Wl.length ++ orig.drop (Wl.length + Um.length)).map (fun q => U₀[q]?) = (Wl ++ Wr).map some := by
  have hlen : orig.length = Wl.length + Um.length + Wr.length := by
    have := congrArg List.length h
    simp only [List.length_map, List.length_append] at this
    omega
  rw [take_append_take_drop orig Wl.length Um.length, List.map_append, List.map_append, List.map_append,
    List.map_append] at h
  have h1 : (orig.take Wl.length).map (fun q => U₀[q]?) = Wl.map some ∧
      ((orig.drop Wl.length).take Um.length).map (fun q => U₀[q]?) ++
        (orig.drop (Wl.length + Um.length)).map (fun q => U₀[q]?) = Um.map some ++ Wr.map some := by
    rw [List.append_assoc, List.append_assoc] at h
    exact List.append_inj h (by simp; omega)
  have h2 := List.append_inj h1.2 (by simp; omega)
  refine ⟨h2.1, ?_⟩
  rw [List.map_append, List.map_append, h1.1, h2.2]

/-- The pieces at all the positions of a word are the word. -/
theorem map_getElem?_range {α : Type} (U₀ : List α) : (List.range U₀.length).map (fun q => U₀[q]?) = U₀.map some := by
  apply List.ext_getElem (by simp)
  intro r h1 h2
  simp

namespace VerFamily

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {S : VerLetters R laws}

end VerFamily

end SymPlGH.Evaluation.Odd.Record
