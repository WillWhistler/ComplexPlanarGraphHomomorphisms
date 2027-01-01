module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotShared
public import SymPlGH.Evaluation.Odd.Record.StoredTableAlgebraic
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomReadingAlgebraic
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReachLive
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole

/-!
# The facts at the corner of the complete entries

Lemmas 15.16 and 15.17 (the atom of the scalars passing the letters; the incidences of the types),
Theorem 15.20,
Lemma 15.24 (the realisation with algebraic entries), Theorem 15.1.

* `VerShared.blockCoeffAlgebraic_of_off`: block coefficients vanishing off the basis tuples of the words of the blocks
  and algebraic on them take finitely many values, all algebraic.
* `WholeLifts.StoredTable.fitCoeff_isAlgebraic_of_reads`: with readings at the members of a table of stored blocks
  reading the normalized projection states within the bound with algebraic coordinates
  (`AtomReading.ReadsAlgebraicWithin`), the fitted coefficients are algebraic: the words of the stored blocks lie within
  the bound.
* `WholeLifts.prod_inc_of_live`: an atom of the scalars passing the letters of a set lies below the incidence of a
  type when some nonzero map is cut by both to itself.
* `WholeLifts.exists_inc_of_sum`: when the incidences of finitely many types sum to the unit, such an atom lies below
  the incidence of one of them (the type of a dead piece).
* `WholeLifts.reach_cutReaders_of_mates`: the readers cut by such an atom reach an atom from every atom at which they
  are live, when their mates at the atoms below it are cut readers of dual pieces (Lemma 15.17, Lemma 15.17).
* `RecordDatum.exists_letterAtom_of_corner`: below an atom `c₀` of the scalars of whole lifts of the datum with the
  wire letters passing the embedded letters, read as `1`, lies an atom `c₁` of the central elements of the datum passing
  every letter, read as `1` (Lemma 15.17: the scalar field; Theorem 15.1: the start).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

namespace VerShared

variable {R : RecordDatum L} {laws : R.Laws}

/-- **The block coefficients take finitely many algebraic values** (Section 15): when they vanish off
the basis tuples of the words of the blocks and are algebraic on them. -/
theorem blockCoeffAlgebraic_of_off (V : VerShared R laws)
    (h0 : ∀ k l, (∀ s : WordIdx V.spin (V.blockSites k), wordIdxNats s ≠ l) → V.blockCoeff k l = 0)
    (halg : ∀ k (s : WordIdx V.spin (V.blockSites k)), IsAlgebraic ℚ (V.blockCoeff k (wordIdxNats s))) :
    V.BlockCoeffAlgebraic := by
  classical
  refine ⟨0 :: (Finset.univ.toList.flatMap fun k : Fin V.blockCount =>
      (Finset.univ : Finset (WordIdx V.spin (V.blockSites k))).toList.map fun s => V.blockCoeff k (wordIdxNats s)),
    ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact isAlgebraic_zero
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hv
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hk
      exact halg k s
  · intro k l
    by_cases h : ∃ s : WordIdx V.spin (V.blockSites k), wordIdxNats s = l
    · obtain ⟨s, rfl⟩ := h
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, by simp, List.mem_map.mpr ⟨s, by simp, rfl⟩⟩)
    · push Not at h
      rw [h0 k l h]
      exact List.mem_cons_self

end VerShared

namespace RecordDatum

namespace WholeLifts

variable {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ} {p : ℕ}
  {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

namespace StoredTable

variable {CL : RecordCodeLegs R laws q} {X : LegGens R q} {Ch : W.LocalCharts rd} {sp : Fin p → ℕ}
  {par : W.Atom → Fin p → ℕ → ZMod 2} {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e} {bound : ℕ}
  {F : W.Atom → Prop}

/-- **The fitted coefficients are algebraic when the readings of the family read algebraically within the bound**
(Section 15): the stored state of a block is a normalized projection state at its member, on a word
within the bound. -/
theorem fitCoeff_isAlgebraic_of_reads (T : W.StoredTable CL X Ch sp par ρ bound F)
    (halg : ∀ e, F e → (ρ e).ReadsAlgebraicWithin CL X Ch bound) (b : Fin T.fitCount) (l : List ℕ) :
    IsAlgebraic ℚ (T.fitCoeff b l) :=
  T.fitCoeff_isAlgebraic (fun b' i j => halg _ (T.member_mem b') _ (T.sites_le b') _ (T.state_normProj b') i j) b l

end StoredTable

variable {ls : Set (Fin R.letters)}

/-- **The cut readers reach an atom from every atom at which they are live** (Lemma 15.17, Lemma 15.17): for an atom
`c₀` of the scalars passing the letters of a set containing the letters of the pieces, at an atom below `c₀` this is
`reach_ne_none` at the cut readers, whose mates there are cut readers of dual pieces; at an atom orthogonal to `c₀`
the cut readers vanish. -/
theorem reach_cutReaders_of_mates (hW : W.Laws) (snake : R.Snake) {c₀ : R.Reg → L.K}
    (hc₀ : (W.scalarLetterAlgebra hW ls).IsAtom c₀) (hls : ∀ a, base a ∈ ls)
    (hR : W.ReaderLaws (cutReaders R c₀ rd)) (hrd : ∀ a, R.OBimod laws (cutReaders R c₀ rd a))
    {Ch : W.LocalCharts (cutReaders R c₀ rd)} (hCh : Ch.Laws)
    (hmate : ∀ k : W.Atom, R.prod k.1 c₀ = k.1 → ∀ a, ∃ (a' : Fin p) (hb : base a' = R.dual (base a)),
      ocut R k.1 (cutReaders R c₀ rd a') = ocut R k.1 (ocast R (congrArg (fun x => [x]) hb).symm
        (congrArg (fun x => [x]) hb).symm (mateLetter laws (base a) (cutReaders R c₀ rd a)))) :
    ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (cutReaders R c₀ rd a) ≠ 0 →
      W.reach (cutReaders R c₀ rd) a e ≠ none := by
  intro a e hne
  rcases atom_prod_cases e hc₀.1.2 hc₀.2.1 hc₀.2.2.1 with he | he
  · exact reach_ne_none hW snake hR hrd hCh hc₀.1.1 hls hc₀.1.2 hc₀.2.2.1 hmate a e he hne
  · exfalso
    apply hne
    show ocut R e.1 (ocut R c₀ (rd a)) = 0
    rw [ocut_ocut laws, he, ocut_zero_left]

end WholeLifts

variable {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters}

/-- **The letter atom below the corner** (Theorem 15.1 and Lemma 15.17: `c₁ ≤ c₀`, both read as
`1`): an atom `c₀` of the
scalars of whole lifts of the datum with the wire letters passing the embedded letters is central and passes every
letter of the datum (`letterCentral_of_range_wemb`), so below it lies an atom `c₁` of the central elements of the datum
passing every letter, read as `1` (`exists_isLetterAtomOn_below`); it is nonzero. -/
theorem exists_letterAtom_of_corner (hW : W.Laws)
    {Wh : (R.adjoinWire W).WholeLifts (adjoinWire_laws laws hW)} (hWh : Wh.Laws) {c₀ : R.Reg → L.K}
    (hc₀ : (Wh.scalarLetterAlgebra hWh (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (R.adjoinWire W).reading i * c₀ i = 1) :
    ∃ c₁ : R.Reg → L.K, R.IsLetterAtomOn laws Set.univ c₁ ∧ ∑ i, R.reading i * c₁ i = 1 ∧
      (R.adjoinWire W).prod c₀ c₁ = c₁ ∧ c₁ ≠ 0 := by
  have hL : R.LetterCentral laws c₀ := letterCentral_of_range_wemb laws hW hc₀.1.1
  obtain ⟨c₁, h1, h2, h3⟩ :=
    exists_isLetterAtomOn_below laws (P := R.letterAlgebra laws Set.univ) hL hc₀.2.2.1 hζ
  exact ⟨c₁, h1, h3, h2, h1.2.2.2.1⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
