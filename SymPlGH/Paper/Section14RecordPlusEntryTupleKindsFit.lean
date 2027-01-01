module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleKinds

/-!
# The start readers of the labels of the turn data (Section 14.10, Lemma 14.47; Lemma 14.37)

A reference datum of the turn data names the variable of the start of its label (`svOf`). The kind of the coordinate
of that variable (`coordKind`) is the reader of the typed letter of its start datum, the typed letter of the leaf of
the variable has its sort, and a tuple of labels in range at the readers reads a slot of that reader there
(`startKinds_of`, the hypothesis `hkind` of `plusOracle_eq_flow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram)

/-- **The variable of the start of the label of a datum** of the turn data: the variable of the label of a reference
datum, `0` elsewhere. -/
def svOf (data : List (SlotDatum RT)) (m : ℕ) : ℕ :=
  match data[m]? with
  | some (.inl (_, t)) => t.2.1.1
  | _ => 0

/-- **The start readers of the labels of the turn data** (`hkind` of `plusOracle_eq_flow`), the coordinates of the
variables being increasing, one per variable, and the tuple carrying at every reader variable a slot of its reader. -/
theorem startKinds_of (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (a₀ : Fin R₀.letters)
    (c : CExpr R₀.signature) (ps : List ℕ) (hps : ps.Pairwise (· < ·)) (hlen : ps.length = (CExpr.varKinds c).length)
    (data : List (SlotDatum RT)) {d : ℕ} (y : List (Fin d))
    (hy : ∀ (v : ℕ) (a' : Fin R₀.letters), (CExpr.varKinds c)[v]? = some (some a') →
      ∃ yv : Fin d, y[v]? = some yv ∧ yv.val < R₀.readerCount a') :
    ∀ m (t : DecoLetter) (a'' : ℕ) (x₀ : ℕ × ℕ) (a : Fin RT.letters),
      data[m]? = some (.inl (a'', t)) → (x₀, t.2.1.1) ∈ varLetters c 0 0 → LeafEntry T inProgram outP X ws 1 c 0 x₀ a →
      svOf data m = t.2.1.1 ∧ ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        coordKind T outP a₀ c ps (ps.getD (svOf data m) 0) = .reader xs ∧ (y[svOf data m]?).map Fin.val = some is.val ∧
        RT.letterSort a = RT.letterSort xs := by
  intro m t a'' x₀ a hm hx hE
  have hsv : svOf data m = t.2.1.1 := by simp [svOf, hm]
  refine ⟨hsv, ?_⟩
  rw [hsv]
  obtain ⟨a', l, h1, h2, h3⟩ := leafEntry_varLifts T inProgram outP X ws c 1 0 0 x₀ t.2.1.1 a hx hE
  simp only [Nat.sub_zero] at h1 h2
  have hv : t.2.1.1 < ps.length := by
    rw [hlen]
    exact (List.getElem?_eq_some_iff.mp h1).1
  have hk := coordKind_getD T outP a₀ c ps hps (t.2.1.1, 0) hv h1
  have hst : varStart T outP a₀ c (t.2.1.1, 0) = (l, a') := by simp only [varStart, h1, h2]
  rw [hst] at hk
  obtain ⟨yv, hyv, hlt⟩ := hy _ _ h1
  refine ⟨T.lo l a', ⟨yv.val, by rw [hreaders₀]; exact hlt⟩, hk, by rw [hyv]; rfl, by rw [h3]⟩

end SymPlGH.Paper.Section14Record
