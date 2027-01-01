module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictTable
public import SymPlGH.Evaluation.Odd.Record.HullSite
public import SymPlGH.Evaluation.Odd.Record.HullProductMain
public import SymPlGH.Evaluation.Odd.Phase.CheckEntries
public import SymPlGH.Evaluation.Odd.Record.PhaseSpinors

/-!
# The product of the stored blocks at an atom is a diagram

Lemma 15.23 (each block density is an actual neutral state up to a scalar, on one of finitely
many rays independent of the size of the tree, and the density is the product of pure densities on
the groups of external
positions of the individual vertices), Lemma 15.24 (the finite list of the realisation contains
these rays).

The groups of a built family are inserted one by one, each new group consecutive in the new word (`Built`). Inserting
the state of a stored block of the table at an atom `e` between the identities of the two parts of the word, after a
diagram of the shorter word, is a diagram of the generators of the table at `e`; in the coordinates of the sites its
fibre reading is the plain insertion of the two readings (`siteKron_one_mul_siteIdx`). So for stored blocks at `e`
fitting the groups of a built family there is a diagram of the generators at `e` whose fibre reading, at every site
coordinate, is the product over the blocks of their site densities (`StoredTable.exists_diag_densL`); by
`density_blkProd` this is the density of the product of the blocks with the Koszul sign.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron sgn)
open HullProduct
open scoped Kronecker

/-! ### The plain insertion of a state between two identities -/

section Sites

variable {p : ℕ} {spin : Fin p → ℕ} {parity : Fin p → ℕ → ZMod 2}

open Phase in
/-- **A state inserted between two identities after a state reads as the plain insertion** in the coordinates of the
sites: the reading at the inserted coordinates times the reading of the outer state at the outer ones. -/
theorem siteKron_one_mul_siteIdx (U₁ M U₃ : List (Fin p))
    (φ : SiteMatrix ℂ (pieceSites spin parity) [] M)
    (Ψ : SiteMatrix ℂ (pieceSites spin parity) [] (U₁ ++ ([] ++ U₃)))
    (a a' : WordIdx spin U₁) (m m' : WordIdx spin M) (c c' : WordIdx spin U₃) :
    (siteKron (1 : SiteMatrix ℂ (pieceSites spin parity) U₁ U₁)
        (siteKron φ (1 : SiteMatrix ℂ (pieceSites spin parity) U₃ U₃)) * Ψ)
        (siteIdx (parity := parity) (appendIdx a (appendIdx m c)) (appendIdx a' (appendIdx m' c'))) () =
      φ (siteIdx (parity := parity) m m') () *
        Ψ (siteIdx (parity := parity) (appendIdx a c) (appendIdx a' c')) () := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (siteIdx (parity := parity) (appendIdx a c) (appendIdx a' c') :
    Overlap.WordSiteIdx (pieceSites spin parity) (U₁ ++ ([] ++ U₃)))]
  · unfold siteKron
    rw [Matrix.submatrix_apply, siteAppendEquiv_siteIdx, siteAppendEquiv_siteIdx, Matrix.kronecker_apply,
      Matrix.one_apply_eq, one_mul]
    rw [Matrix.submatrix_apply]
    change (φ ⊗ₖ (1 : SiteMatrix ℂ (pieceSites spin parity) U₃ U₃))
        (Overlap.siteAppendEquiv (pieceSites spin parity) M U₃
          (siteIdx (parity := parity) (appendIdx m c) (appendIdx m' c')))
        ((), siteIdx (parity := parity) c c') * _ = _
    rw [siteAppendEquiv_siteIdx, Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro x _ hx
    obtain ⟨t, t', rfl⟩ : ∃ t t', x = siteIdx (parity := parity) t t' :=
      ⟨_, _, (siteIdx_rowOf_colOf x).symm⟩
    obtain ⟨a₂, c₂, rfl⟩ := exists_appendIdx t
    obtain ⟨a₂', c₂', rfl⟩ := exists_appendIdx t'
    unfold siteKron
    rw [Matrix.submatrix_apply, siteAppendEquiv_siteIdx, siteAppendEquiv_siteIdx, Matrix.kronecker_apply,
      Matrix.submatrix_apply]
    change _ * (φ ⊗ₖ (1 : SiteMatrix ℂ (pieceSites spin parity) U₃ U₃))
        (Overlap.siteAppendEquiv (pieceSites spin parity) M U₃
          (siteIdx (parity := parity) (appendIdx m c) (appendIdx m' c')))
        ((), siteIdx (parity := parity) c₂ c₂') * _ = 0
    rw [siteAppendEquiv_siteIdx, Matrix.kronecker_apply]
    by_cases h1 : siteIdx (parity := parity) a a' = siteIdx (parity := parity) a₂ a₂'
    · by_cases h2 : siteIdx (parity := parity) c c' = siteIdx (parity := parity) c₂ c₂'
      · exfalso
        apply hx
        have e1 := congrArg spinorDensity.rowOf h1
        have e1' := congrArg spinorDensity.colOf h1
        have e2 := congrArg spinorDensity.rowOf h2
        have e2' := congrArg spinorDensity.colOf h2
        rw [rowOf_siteIdx, rowOf_siteIdx] at e1 e2
        rw [colOf_siteIdx, colOf_siteIdx] at e1' e2'
        rw [e1, e1', e2, e2']
      · rw [Matrix.one_apply_ne h2]
        simp
    · rw [Matrix.one_apply_ne h1]
      simp
  · intro h
    exact absurd (Finset.mem_univ _) h

end Sites

/-! ### The diagram of the stored blocks of a built family -/

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {S : VerShared R laws} {rd : R.PieceReaders S.base}
  {Ch : W.LocalCharts rd} {par : W.Atom → Fin S.pieces → ℕ → ZMod 2}
  {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty S.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

/-- A list of indexed blocks whose positions are moved groups and a last consecutive group splits accordingly. -/
theorem split_idxBlocks {κ : Type} (l m : ℕ) :
    ∀ (bl : List (κ × List ℕ)) (ps : List (List ℕ)),
      bl.map Prod.snd = ps.map (List.map (gapMove l m)) ++ [List.range' l m] →
      ∃ (bl₀ : List (κ × List ℕ)) (k : κ), bl₀.map Prod.snd = ps ∧
        bl = bl₀.map (fun B => (B.1, B.2.map (gapMove l m))) ++ [(k, List.range' l m)] := by
  intro bl ps hbl
  obtain ⟨bl₁, bl₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp hbl
  obtain ⟨B, rfl⟩ : ∃ B, bl₂ = [B] := by
    rcases bl₂ with _ | ⟨B, _ | ⟨B', bl₂⟩⟩
    · simp at h₂
    · exact ⟨B, rfl⟩
    · simp at h₂
  have key : ∀ (bl₁ : List (κ × List ℕ)) (ps : List (List ℕ)), bl₁.map Prod.snd = ps.map (List.map (gapMove l m)) →
      ∃ bl₀ : List (κ × List ℕ), bl₀.map Prod.snd = ps ∧ bl₁ = bl₀.map fun B => (B.1, B.2.map (gapMove l m)) := by
    intro bl₁
    induction bl₁ with
    | nil => intro ps h; cases ps with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons _ _ => simp at h
    | cons B bl₁ ih => intro ps h; cases ps with
      | nil => simp at h
      | cons x ps =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨bl₀, h₁, h₂⟩ := ih ps h.2
        refine ⟨(B.1, x) :: bl₀, by simp [h₁], ?_⟩
        rw [List.map_cons, ← h₂, ← h.1]
  obtain ⟨bl₀, hbl₀, rfl⟩ := key bl₁ ps h₁
  refine ⟨bl₀, B.1, hbl₀, ?_⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h₂
  rw [← h₂]

/-- The pieces at moved positions of a word with a consecutive group are those of the word without the group. -/
theorem getElem?_gapMove_append {α : Type} (U₁ U₂ U₃ : List α) (q : ℕ) :
    (U₁ ++ (U₂ ++ U₃))[gapMove U₁.length U₂.length q]? = (U₁ ++ U₃)[q]? := by
  unfold gapMove
  split_ifs with h
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    congr 1
    omega
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

/-- The pieces at a consecutive group of a word are the middle part. -/
theorem map_getElem?_range'_append {α : Type} (U₁ U₂ U₃ : List α) :
    (List.range' U₁.length U₂.length).map (fun q => (U₁ ++ (U₂ ++ U₃))[q]?) = U₂.map some := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
  have hi : i < U₂.length := by simpa using h2
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi]

namespace StoredTable

variable (T : W.StoredTable CL X Ch S.spin par ρ bound F)

open Classical Phase in
/-- **The diagram of the stored blocks of a built family** (Section 15): for stored blocks at an atom
`e` fitting the groups of a built family on a word `U`, there is a diagram of the generators of the table at `e` from
the empty word to `U` whose fibre reading at every site coordinate is the product over the blocks of their site
densities. -/
theorem exists_diag_densL (e : W.Atom) :
    ∀ {n : ℕ} {ps : List (List ℕ)}, Built n ps → ∀ (U : List (Fin S.pieces)), U.length = n →
      ∀ (bl : List (Fin T.count × List ℕ)), bl.map Prod.snd = ps →
      (∀ kp ∈ bl, T.member kp.1 = e ∧ kp.2.map (fun q => U[q]?) = (T.sites kp.1).map some) →
      ∃ d : Diag (T.genDataAt e).gens [] U, ∀ s s' : WordIdx S.spin U,
        d.omega (siteIdx (parity := S.parity) s s') () =
          (bl.map fun kp => densL (wordProfile S.parity U) (T.coeff kp.1, kp.2) (wordIdxNats s)
            (wordIdxNats s')).prod
  | _, _, .nil, U, hU, bl, hbl, _ => by
    obtain rfl : U = [] := List.eq_nil_of_length_eq_zero hU
    obtain rfl : bl = [] := List.map_eq_nil_iff.mp hbl
    exact ⟨Diag.id [], fun _ _ => rfl⟩
  | _, _, .ins (n := n) (ps := ps) l m hl hB, U, hU, bl, hbl, hfit => by
    obtain ⟨bl₀, b, hbl₀, rfl⟩ := split_idxBlocks l m bl ps hbl
    -- the word as the two outer parts and the group
    obtain ⟨U₁, U₂, U₃, rfl, h₁, h₂⟩ : ∃ U₁ U₂ U₃ : List (Fin S.pieces), U = U₁ ++ (U₂ ++ U₃) ∧
        U₁.length = l ∧ U₂.length = m :=
      ⟨U.take l, (U.drop l).take m, U.drop (l + m), by
        rw [← List.drop_drop, List.take_append_drop, List.take_append_drop], by
        simp only [List.length_take]; omega, by simp only [List.length_take, List.length_drop]; omega⟩
    subst h₁ h₂
    have hnew := hfit _ (List.mem_append_right _ (List.mem_singleton_self _))
    have hsb : T.sites b = U₂ := by
      have e := hnew.2
      rw [map_getElem?_range'_append] at e
      exact (List.map_injective_iff.mpr (Option.some_injective _) e).symm
    subst hsb
    have hU₃ : (U₁ ++ U₃).length = n := by
      simp only [List.length_append] at hU ⊢
      omega
    obtain ⟨d₀, hd₀⟩ := exists_diag_densL e hB (U₁ ++ U₃) hU₃ bl₀ hbl₀ (fun kp hkp => by
      have h := hfit _ (List.mem_append_left _ (List.mem_map_of_mem hkp))
      refine ⟨h.1, ?_⟩
      rw [← h.2, List.map_map]
      exact List.map_congr_left fun q _ => (getElem?_gapMove_append U₁ (T.sites b) U₃ q).symm)
    refine ⟨Diag.comp (Diag.tensor (Diag.id (G := (T.genDataAt e).gens) U₁)
      (Diag.tensor (Diag.gen (G := (T.genDataAt e).gens) b) (Diag.id (G := (T.genDataAt e).gens) U₃))) d₀,
      fun s s' => ?_⟩
    obtain ⟨a, mc, rfl⟩ := exists_appendIdx s
    obtain ⟨m₁, c, rfl⟩ := exists_appendIdx mc
    obtain ⟨a', mc', rfl⟩ := exists_appendIdx s'
    obtain ⟨m₁', c', rfl⟩ := exists_appendIdx mc'
    simp only [Diag.omega]
    refine (siteKron_one_mul_siteIdx U₁ (T.sites b) U₃ _ d₀.omega a a' m₁ m₁' c c').trans ?_
    have hmb : T.member b = e := hnew.1
    simp only [StoredTable.genDataAt, genDataAtOf, hmb, ↓reduceIte]
    erw [hd₀ (appendIdx a c) (appendIdx a' c')]
    rw [List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, mul_comm]
    -- the moved blocks
    have hlen : ∀ (x : WordIdx S.spin U₁) (y : WordIdx S.spin (T.sites b)) (z : WordIdx S.spin U₃),
        wordIdxNats (appendIdx x (appendIdx y z)) = wordIdxNats x ++ wordIdxNats y ++ wordIdxNats z := by
      intro x y z
      rw [wordIdxNats_appendIdx, wordIdxNats_appendIdx, List.append_assoc]
    have hcol : ∀ (x : WordIdx S.spin U₁) (y : WordIdx S.spin (T.sites b)) (z : WordIdx S.spin U₃),
        colL (wordIdxNats (appendIdx x (appendIdx y z))) U₁.length (T.sites b).length =
          wordIdxNats (appendIdx x z) := by
      intro x y z
      rw [hlen, wordIdxNats_appendIdx]
      exact colL_split (length_wordIdxNats x) (length_wordIdxNats y)
    have hwlen : U₁.length + (T.sites b).length ≤ (U₁ ++ (T.sites b ++ U₃)).length := by
      simp only [List.length_append]; omega
    congr 1
    · rw [List.map_map]
      refine congrArg List.prod (List.map_congr_left fun B _ => ?_)
      simp only [Function.comp_apply]
      have hL : ∀ (x : WordIdx S.spin U₁) (y : WordIdx S.spin (T.sites b)) (z : WordIdx S.spin U₃),
          U₁.length + (T.sites b).length ≤ (wordIdxNats (appendIdx x (appendIdx y z))).length := by
        intro x y z
        rw [length_wordIdxNats]
        exact hwlen
      have hcw : colW (U₁ ++ (T.sites b ++ U₃)) U₁.length (T.sites b).length = U₁ ++ U₃ := by
        unfold colW
        rw [List.take_left' rfl, show U₁.length + (T.sites b).length = (U₁ ++ T.sites b).length by simp,
          ← List.append_assoc, List.drop_left' rfl]
      refine Eq.symm (densL_map (wordProfile S.parity (U₁ ++ (T.sites b ++ U₃))) (wordProfile S.parity (U₁ ++ U₃))
        (gapMove U₁.length (T.sites b).length) _ _ _ _ (T.coeff B.1, B.2)
        (fun q _ => ⟨?_, ?_⟩) (fun q _ => ?_) (fun q _ => ?_))
      · rw [getD_gapMove_colL (hL a m₁ c) q, hcol, wordProfile_gapMove (parity := S.parity) hwlen, hcw]
      · rw [getD_gapMove_colL (hL a' m₁' c') q, hcol, wordProfile_gapMove (parity := S.parity) hwlen, hcw]
      · rw [getD_gapMove_colL (hL a m₁ c) q, hcol]
      · rw [getD_gapMove_colL (hL a' m₁' c') q, hcol]
    -- the inserted block
    · rw [spinorDensity_apply, rowOf_siteIdx, colOf_siteIdx, signExp_siteIdx]
      unfold densL
      have hwin : ∀ (x : WordIdx S.spin U₁) (y : WordIdx S.spin (T.sites b)) (z : WordIdx S.spin U₃),
          (List.range' U₁.length (T.sites b).length).map
              (fun q => (wordIdxNats (appendIdx x (appendIdx y z))).getD q 0) =
            wordIdxNats y := by
        intro x y z
        rw [hlen]
        apply List.ext_getElem (by simp [length_wordIdxNats])
        intro i h1 h2
        have hi : i < (T.sites b).length := by simpa using h1
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getD_eq_getElem?_getD]
        rw [List.append_assoc, List.getElem?_append_right (by rw [length_wordIdxNats]; omega), length_wordIdxNats,
          Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [length_wordIdxNats]; exact hi),
          List.getElem?_eq_getElem h2]
        rfl
      rw [hwin a m₁ c, hwin a' m₁' c']
      congr 2
      have hr : List.range' U₁.length (T.sites b).length =
          (List.range (T.sites b).length).map (· + U₁.length) := by
        rw [List.range'_eq_map_range]
        exact List.map_congr_left fun i _ => Nat.add_comm _ _
      rw [hr]
      refine (siteSignL_map _ _ (· + U₁.length) _ _ _ _ _ (fun i hi => ⟨?_, ?_⟩)).symm
      · have hi' := List.mem_range.mp hi
        rw [wordProfile_eq, wordProfile_eq, hlen, List.append_assoc,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_append_left hi']
        congr 2
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [length_wordIdxNats]; omega), length_wordIdxNats, Nat.add_sub_cancel,
          List.getElem?_append_left (by rw [length_wordIdxNats]; exact hi')]
      · have hi' := List.mem_range.mp hi
        rw [wordProfile_eq, wordProfile_eq, hlen, List.append_assoc,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_append_left hi']
        congr 2
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [length_wordIdxNats]; omega), length_wordIdxNats, Nat.add_sub_cancel,
          List.getElem?_append_left (by rw [length_wordIdxNats]; exact hi')]

end StoredTable

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
