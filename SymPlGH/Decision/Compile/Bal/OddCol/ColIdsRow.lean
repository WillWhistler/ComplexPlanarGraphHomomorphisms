module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColIdsEnc

/-!
# The rows of the column part of a certificate of the odd branch

Section 43 with Theorem 44.2, completeness direction. At a shape read in balanced data with the declared slots of the
odd branch and the appended slots of a column table (the setting of `ColIds`), the left sides of the rows of the
layout evaluate to the values of the table (`ev_emptyRow`, `ev_joinRow`, `ev_bendRow`, `ev_leafRow`), the terms of a
row to the value of its terms (`ev_rowTerms`), and so every row identity `lhs = Σ B r` holds (`idOK_colReq`; the row
tests read forwards: the table lists the decomposition of every left side).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Compile.Bal.RowsTok SymPlGH.Decision.Compile.Bal.RowsEnc SymPlGH.Decision.Compile.Bal.RowsRd
open SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Decision.Spaces.Words

/-! ### Word objects of the model -/

section Obj

variable {Db : BalData} {s : Shape} {A : ℕ → FM} (hB : BalFacts Db s A)

/-- The object of the right-nested word of a code list in the model of a shape read in balanced data. -/
def BalFacts.wo (l : List ℕ) : hB.model.C := real (gl hB.model.R hB.model.D) (s.canonG l)

/-- The letter list of the opened object of a code list is its opened list. -/
theorem BalFacts.ol_wo {l : List ℕ} (h : ∀ c ∈ l, c ≠ 0 ∧ c ≤ s.dims.length) : hB.model.r.ol (hB.wo l) = olc l :=
  (Cols.ol_canonG (M := hB.model) h).1

/-- The size of the opened object of a code list is the size of its opened list. -/
theorem BalFacts.osz_wo {l : List ℕ} (h : ∀ c ∈ l, c ≠ 0 ∧ c ≤ s.dims.length) :
    hB.model.r.osz (hB.wo l) = szL Db.dimU (olc l) := by
  show szL hB.model.r.dim (hB.model.r.ol _) = _
  rw [hB.ol_wo h]
  rfl

/-- The size of the unit in the balanced model is the size of the reference. -/
theorem BalFacts.osz_unit : hB.model.r.osz (𝟙_ hB.model.C) = szL Db.dimU [0] := by
  show szL hB.model.r.dim (hB.model.r.ol _) = _
  rw [Cols.ol_unitC]
  rfl

include hB in
/-- The actions on the opened letter list of a list of valid codes pass the action check. -/
theorem BalFacts.actOK_olc {l : List ℕ} (h : ∀ c ∈ l, c ≠ 0 ∧ c ≤ s.dims.length) : ActOK (s := s) (olc l) :=
  hB.actOK fun c hc => by
    unfold olc at hc
    split_ifs at hc
    · rw [List.mem_singleton.1 hc]; exact Nat.zero_le _
    · exact (h c hc).2

end Obj

/-- The `a`-th column of the column layout has slot `N + k + 6 + a` and the codes of the `a`-th
    column. -/
theorem getD_layColsC {N k : ℕ} {cols : List (List ℕ × FM)} {a : ℕ} (ha : a < cols.length) :
    (layColsC N k cols).getD a (0, []) = (N + k + 6 + a, (cols.getD a ([], 0)).1) := by
  rw [List.getD_eq_getElem _ _ (by simp [layColsC]; exact ha), List.getD_eq_getElem _ _ ha]
  simp [layColsC]

/-! ### The join rows -/

section Join

variable {Db : BalData} {s : Shape} {A : ℕ → FM} (hB : BalFacts Db s A) {cc : CycCode} [NeZero cc.2.2.1]
  {cL : Bool → ℕ} {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab Db.flatCat (etaV Db.F) cc cL iota)
  {N : ℕ} {t : ℕ → ℂ} (hsl : s.SlotsAt A N (T.colTl s.kdim t)) (ht : ∀ i < s.kdim, t i = s.trL A i)
  (hcols : ∀ a ∈ T.cols, ∀ c ∈ a.1, c ≠ 0 ∧ c ≤ s.dims.length)

local notation "ev" => Ev (s.mat A) s.rows s.cols

include hB hsl ht hcols

/-- A column slot reads its column on the word object of its codes. -/
theorem ev_col_wo {a : ℕ} (ha : a < T.cols.length) :
    ev [(0, N + s.kdim + 6 + a, 0)] (hB.model.r.osz (hB.wo (T.cols.getD a ([], 0)).1), 1, (T.cols.getD a ([], 0)).2) :=
  ev_sizes (ev_col hB T hsl ha) (hB.osz_wo (col_codes_getD hB T hsl ht hcols ha)).symm rfl

/-- **The left side of a join row evaluates to the join value** (`joinLhsC`, `joinL`). -/
theorem ev_joinRow {a b : ℕ} (ha : a < T.cols.length) (hb : b < T.cols.length) :
    ev (joinLhsC s (basIdx N s.kdim) ((layColsC N s.kdim T.cols).getD a (0, []))
        ((layColsC N s.kdim T.cols).getD b (0, [])))
      (szL Db.dimU (olc ((T.cols.getD a ([], 0)).1 ++ (T.cols.getD b ([], 0)).1)), 1,
        joinL Db.flatCat (T.cols.getD a ([], 0)) (T.cols.getD b ([], 0))) := by
  rw [getD_layColsC ha, getD_layColsC hb]
  have hk := hB.kpos
  have hbas := basisOK_tab T hsl
  have h0 := hB.actSz 0 (Nat.zero_le _)
  have hca := col_codes_getD hB T hsl ht hcols ha
  have hcb := col_codes_getD hB T hsl ht hcols hb
  have Ea := ev_col_wo hB T hsl ht hcols ha
  have Eb := ev_col_wo hB T hsl ht hcols hb
  have hola := hB.ol_wo hca
  have holb := hB.ol_wo hcb
  have hu : Db.flatCat.u = 0 := rfl
  unfold Cols.joinLhsC joinL
  by_cases h1 : (T.cols.getD a ([], 0)).1 = []
  · simp only [h1, ↓reduceIte, List.nil_append, hu]
    have hok : ActOK (s := s) ([0] ++ olc (T.cols.getD b ([], 0)).1) := by
      refine hB.actOK fun c hc => ?_
      rcases List.mem_append.1 hc with hc | hc
      · rw [List.mem_singleton.1 hc]; exact Nat.zero_le _
      · unfold olc at hc
        split_ifs at hc
        · rw [List.mem_singleton.1 hc]; exact Nat.zero_le _
        · exact (hcb c hc).2
    have Ea' : ev [(0, N + s.kdim + 6 + a, 0)] (hB.model.r.osz (𝟙_ hB.model.C), 1, (T.cols.getD a ([], 0)).2) := by
      refine ev_sizes (ev_col hB T hsl ha) ?_ rfl
      rw [hB.osz_unit, h1]
      rfl
    have Star := ev_star hk Cols.ol_unitC holb (by simp) hok Ea' Eb
    have Lu := rd_lu hk hbas h0 (hB.wo (T.cols.getD b ([], 0)).1) (by rw [holb]; exact olc_ne _)
      (by rw [holb]; exact hB.actOK_olc hcb)
    rw [holb] at Lu
    have E := ev_mul Lu Star 0 0
    refine ev_congr E (Prod.ext (hB.osz_wo hcb) (Prod.ext rfl ?_))
    show fmul (hB.model.r.osz _) (hB.model.r.osz _) (1 * 1) (hB.model.r.read (λ_ _).hom)
      (tensorEnc hB.model.r _ _ 1 1 _ _) = _
    rw [read_leftUnitor_eq, tensorEnc_eq_starOn, holb, Cols.ol_unitC, hB.osz_wo hcb]
    have e2 : hB.model.r.osz (𝟙_ hB.model.C ⊗ hB.wo (T.cols.getD b ([], 0)).1) =
        szL Db.dimU (0 :: olc (T.cols.getD b ([], 0)).1) := by
      show szL hB.model.r.dim (hB.model.r.ol _) = _
      rw [hB.model.r.ol_tensor, Cols.ol_unitC, holb]
      rfl
    rw [e2]
    rfl
  · by_cases h2 : (T.cols.getD b ([], 0)).1 = []
    · simp only [h1, h2, ↓reduceIte, List.append_nil, hu]
      have hok : ActOK (s := s) ((T.cols.getD a ([], 0)).1 ++ [0]) := by
        refine hB.actOK fun c hc => ?_
        rcases List.mem_append.1 hc with hc | hc
        · exact (hca c hc).2
        · rw [List.mem_singleton.1 hc]; exact Nat.zero_le _
      have hola' : hB.model.r.ol (hB.wo (T.cols.getD a ([], 0)).1) = (T.cols.getD a ([], 0)).1 := by
        rw [hola, olc_of_ne h1]
      have Eb' : ev [(0, N + s.kdim + 6 + b, 0)] (hB.model.r.osz (𝟙_ hB.model.C), 1, (T.cols.getD b ([], 0)).2) := by
        refine ev_sizes (ev_col hB T hsl hb) ?_ rfl
        rw [hB.osz_unit, h2]
        rfl
      have Star := ev_star hk hola' Cols.ol_unitC (by simp) hok Ea Eb'
      have hokA : ActOK (s := s) (T.cols.getD a ([], 0)).1 := hB.actOK fun c hc => (hca c hc).2
      have Ru := rd_ru hk hbas h0 (hB.wo (T.cols.getD a ([], 0)).1) (by rw [hola']; exact h1)
        (by rw [hola']; exact hokA)
      rw [hola'] at Ru
      have E := ev_mul Ru Star 0 0
      refine ev_congr E (Prod.ext ?_ (Prod.ext rfl ?_))
      · rw [hB.osz_wo hca, olc_of_ne h1]
      · show fmul (hB.model.r.osz _) (hB.model.r.osz _) (1 * 1) (hB.model.r.read (ρ_ _).hom)
          (tensorEnc hB.model.r _ _ 1 1 _ _) = _
        rw [read_rightUnitor_eq, tensorEnc_eq_starOn, hola', Cols.ol_unitC, hB.osz_wo hca, olc_of_ne h1]
        have e2 : hB.model.r.osz (hB.wo (T.cols.getD a ([], 0)).1 ⊗ 𝟙_ hB.model.C) =
            szL Db.dimU ((T.cols.getD a ([], 0)).1 ++ [0]) := by
          show szL hB.model.r.dim (hB.model.r.ol _) = _
          rw [hB.model.r.ol_tensor, Cols.ol_unitC, hola']
          rfl
        rw [e2]
        rfl
    · simp only [h1, h2, ↓reduceIte]
      have hola' : hB.model.r.ol (hB.wo (T.cols.getD a ([], 0)).1) = (T.cols.getD a ([], 0)).1 := by
        rw [hola, olc_of_ne h1]
      have holb' : hB.model.r.ol (hB.wo (T.cols.getD b ([], 0)).1) = (T.cols.getD b ([], 0)).1 := by
        rw [holb, olc_of_ne h2]
      have hok : ActOK (s := s) ((T.cols.getD a ([], 0)).1 ++ (T.cols.getD b ([], 0)).1) := by
        refine hB.actOK fun c hc => ?_
        rcases List.mem_append.1 hc with hc | hc
        · exact (hca c hc).2
        · exact (hcb c hc).2
      have Star := ev_star hk hola' holb' (fun h => h1 (List.append_eq_nil_iff.1 h).1) hok Ea Eb
      refine ev_congr Star (Prod.ext ?_ (Prod.ext rfl ?_))
      · show szL hB.model.r.dim (hB.model.r.ol _) = _
        rw [hB.model.r.ol_tensor, hola', holb', olc_of_ne (fun h => h1 (List.append_eq_nil_iff.1 h).1)]
        rfl
      · rw [tensorEnc_eq_starOn, hola', holb']
        rfl

end Join

/-! ### The bend rows -/

/-- The cup of sign `y` has literals `y` and `not y` as its two entries. -/
theorem cupOf_lit (cc : CycCode) (y : Bool) : (cupOf cc y).2.1 = y.toNat ∧ (cupOf cc y).2.2 = (!y).toNat := by
  cases y <;> exact ⟨rfl, rfl⟩

section Bend

variable {Db : BalData} {s : Shape} {A : ℕ → FM} (hB : BalFacts Db s A) {cc : CycCode} [NeZero cc.2.2.1]
  {cL : Bool → ℕ} {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab Db.flatCat (etaV Db.F) cc cL iota)
  {N : ℕ} {t : ℕ → ℂ} (hsl : s.SlotsAt A N (T.colTl s.kdim t)) (ht : ∀ i < s.kdim, t i = s.trL A i)
  (hcols : ∀ a ∈ T.cols, ∀ c ∈ a.1, c ≠ 0 ∧ c ≤ s.dims.length) (hc_l : ∀ b, cL b ≠ 0 ∧ cL b ≤ s.dims.length)
  (hdecl : s.SlotsAt A 0 (oddDecl cc iota))

local notation "ev" => Ev (s.mat A) s.rows s.cols

include hB hsl ht hcols hc_l hdecl

/-- **The left side of a bend row evaluates to the bend value** (`bendLhsC`, `bendL`). -/
theorem ev_bendRow (y : Bool) {a : ℕ} (ha : a < T.cols.length) :
    ev (bendLhsC s (basIdx N s.kdim) (litLC cL N s.kdim) (cupOf cc y) ((layColsC N s.kdim T.cols).getD a (0, [])))
      (szL Db.dimU (olc (cL y :: ((T.cols.getD a ([], 0)).1 ++ [cL (!y)]))), 1,
        bendL Db.flatCat (litQ cc) (cL y) (cL (!y)) (T.enc y) (T.enc (!y)) (cupLit cc y) (T.cols.getD a ([], 0))) := by
  rw [getD_layColsC ha]
  obtain ⟨hc1, hc2⟩ := cupOf_lit cc y
  have hk := hB.kpos
  have hbas := basisOK_tab T hsl
  have h0 := hB.actSz 0 (Nat.zero_le _)
  have hca := col_codes_getD hB T hsl ht hcols ha
  have Ea := ev_col_wo hB T hsl ht hcols ha
  have hola := hB.ol_wo hca
  have hu : Db.flatCat.u = 0 := rfl
  have hcy : ∀ c ∈ [cL y], c ≠ 0 ∧ c ≤ s.dims.length := fun c hc => by
    rw [List.mem_singleton.1 hc]; exact hc_l y
  have hcy' : ∀ c ∈ [cL (!y)], c ≠ 0 ∧ c ≤ s.dims.length := fun c hc => by
    rw [List.mem_singleton.1 hc]; exact hc_l (!y)
  have hY : hB.model.r.ol (hB.wo [cL y]) = [cL y] := by rw [hB.ol_wo hcy, olc_of_ne (by simp)]
  have hY' : hB.model.r.ol (hB.wo [cL (!y)]) = [cL (!y)] := by rw [hB.ol_wo hcy', olc_of_ne (by simp)]
  have hoszY : hB.model.r.osz (hB.wo [cL y]) = Db.dimU (cL y) := by
    rw [hB.osz_wo hcy, olc_of_ne (by simp)]; simp [szL]
  have hoszY' : hB.model.r.osz (hB.wo [cL (!y)]) = Db.dimU (cL (!y)) := by
    rw [hB.osz_wo hcy', olc_of_ne (by simp)]; simp [szL]
  have Ej : ev [(0, N + s.kdim + 1 + y.toNat, 0)] (hB.model.r.osz (hB.wo [cL y]), litQ cc, T.enc y) :=
    ev_sizes (ev_j hB T hsl y) hoszY.symm rfl
  have Ej' : ev [(0, N + s.kdim + 1 + (!y).toNat, 0)] (hB.model.r.osz (hB.wo [cL (!y)]), litQ cc, T.enc (!y)) :=
    ev_sizes (ev_j hB T hsl (!y)) hoszY'.symm rfl
  have Ecup : ev [(0, (cupOf cc y).1, 0)] (litQ cc * (1 * litQ cc), 1, cupLit cc y) :=
    ev_sizes (ev_cup hdecl y) (by rw [Nat.one_mul]) rfl
  have hokY : ActOK (s := s) [cL y] := hB.actOK fun c hc => (hcy c hc).2
  have hokY' : ActOK (s := s) [cL (!y)] := hB.actOK fun c hc => (hcy' c hc).2
  unfold Cols.bendLhsC bendL
  simp only [hc1, hc2, sortW_litLC, sortJ_litLC]
  by_cases h1 : (T.cols.getD a ([], 0)).1 = []
  · simp only [h1, ↓reduceIte, List.nil_append, hu]
    have Ea' : ev [(0, N + s.kdim + 6 + a, 0)] (hB.model.r.osz (𝟙_ hB.model.C), 1, (T.cols.getD a ([], 0)).2) := by
      refine ev_sizes (ev_col hB T hsl ha) ?_ rfl
      rw [hB.osz_unit, h1]
      rfl
    have hok1 : ActOK (s := s) ([0] ++ [cL (!y)]) := by
      refine hB.actOK fun c hc => ?_
      rcases List.mem_append.1 hc with hc | hc
      · rw [List.mem_singleton.1 hc]; exact Nat.zero_le _
      · exact (hcy' c hc).2
    have Inner := ev_star hk Cols.ol_unitC hY' (by simp) hok1 Ea' Ej'
    have hol1 : hB.model.r.ol (𝟙_ hB.model.C ⊗ hB.wo [cL (!y)]) = [0] ++ [cL (!y)] := by
      rw [hB.model.r.ol_tensor, Cols.ol_unitC, hY']
    have hok2 : ActOK (s := s) ([cL y] ++ ([0] ++ [cL (!y)])) := hokY.append hok1
    have Outer := ev_star hk hY hol1 (by simp) hok2 Ej Inner
    have EC := ev_mul Outer Ecup 0 0
    rw [List.append_assoc] at EC
    have Lu := rd_lu hk hbas h0 (hB.wo [cL (!y)]) (by rw [hY']; simp) (by rw [hY']; exact hokY')
    have Wl := rd_wl hk (hB.wo [cL y]) Lu (by rw [hY]; simp) (by rw [hY]; exact hokY) (by rw [hY']; exact hokY')
    rw [hY, hY'] at Wl
    have E := ev_mul Wl EC 0 0
    refine ev_congr E (Prod.ext ?_ (Prod.ext rfl ?_))
    · show szL hB.model.r.dim (hB.model.r.ol _) = _
      rw [hB.model.r.ol_tensor, hY, hY']
      rfl
    · show fmul (hB.model.r.osz _) (hB.model.r.osz _) 1 (hB.model.r.read (_ ◁ (λ_ _).hom)) _ = _
      rw [read_whiskerLeft_eq, read_leftUnitor_eq, hY, hY', hol1, tensorEnc_eq_starOn, tensorEnc_eq_starOn, hY, hol1,
        Cols.ol_unitC, hY']
      have e1 : hB.model.r.osz (hB.wo [cL y] ⊗ hB.wo [cL (!y)]) = szL Db.dimU [cL y, cL (!y)] := by
        show szL hB.model.r.dim (hB.model.r.ol _) = _
        rw [hB.model.r.ol_tensor, hY, hY']
        rfl
      have e2 : hB.model.r.osz (hB.wo [cL y] ⊗ (𝟙_ hB.model.C ⊗ hB.wo [cL (!y)])) =
          szL Db.dimU [cL y, 0, cL (!y)] := by
        show szL hB.model.r.dim (hB.model.r.ol _) = _
        rw [hB.model.r.ol_tensor, hY, hol1]
        rfl
      rw [e1, e2]
      rfl
  · simp only [h1, ↓reduceIte]
    have hola' : hB.model.r.ol (hB.wo (T.cols.getD a ([], 0)).1) = (T.cols.getD a ([], 0)).1 := by
      rw [hola, olc_of_ne h1]
    have hokA : ActOK (s := s) (T.cols.getD a ([], 0)).1 := hB.actOK fun c hc => (hca c hc).2
    have Inner := ev_star hk hola' hY' (by simp) (hokA.append hokY') Ea Ej'
    have hol1 : hB.model.r.ol (hB.wo (T.cols.getD a ([], 0)).1 ⊗ hB.wo [cL (!y)]) =
        (T.cols.getD a ([], 0)).1 ++ [cL (!y)] := by
      rw [hB.model.r.ol_tensor, hola', hY']
    have Outer := ev_star hk hY hol1 (by simp) (hokY.append (hokA.append hokY')) Ej Inner
    have EC := ev_mul Outer Ecup 0 0
    rw [List.append_assoc] at EC
    refine ev_congr EC (Prod.ext ?_ (Prod.ext rfl ?_))
    · show szL hB.model.r.dim (hB.model.r.ol _) = _
      rw [hB.model.r.ol_tensor, hY, hol1, olc_of_ne (by simp)]
      rfl
    · rw [tensorEnc_eq_starOn, tensorEnc_eq_starOn, hY, hol1, hola', hY']
      have e1 : hB.model.r.osz (hB.wo [cL y] ⊗ (hB.wo (T.cols.getD a ([], 0)).1 ⊗ hB.wo [cL (!y)])) =
          szL Db.dimU (cL y :: ((T.cols.getD a ([], 0)).1 ++ [cL (!y)])) := by
        show szL hB.model.r.dim (hB.model.r.ol _) = _
        rw [hB.model.r.ol_tensor, hY, hol1]
        rfl
      rw [e1]
      rfl

end Bend

/-! ### The rows -/

/-- Every row description is the unit, a pair of columns, or one of the remaining listed kinds. -/
theorem mem_rowDs {nc nL : ℕ} {dd : RowD} (h : dd ∈ rowDs nc nL) :
    dd = Sum.inl () ∨ (∃ a b, a < nc ∧ b < nc ∧ dd = Sum.inr (Sum.inl (a, b))) ∨
      (∃ y a, a < nc ∧ dd = Sum.inr (Sum.inr (Sum.inl (y, a)))) ∨
        (∃ l, l < nL ∧ dd = Sum.inr (Sum.inr (Sum.inr l))) := by
  simp only [rowDs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.mem_nil_iff, or_false] at h
  rcases h with ((h | ⟨a, ha, b, hb, rfl⟩) | ⟨y, -, a, ha, rfl⟩) | ⟨l, hl, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨a, b, ha, hb, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨y, a, ha, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨l, hl, rfl⟩))

section Rows

variable {Db : BalData} {s : Shape} {A : ℕ → FM} (hB : BalFacts Db s A) {cc : CycCode} [NeZero cc.2.2.1]
  {cL : Bool → ℕ} {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab Db.flatCat (etaV Db.F) cc cL iota)
  {N : ℕ} {t : ℕ → ℂ} (hsl : s.SlotsAt A N (T.colTl s.kdim t)) (ht : ∀ i < s.kdim, t i = s.trL A i)
  (hcols : ∀ a ∈ T.cols, ∀ c ∈ a.1, c ≠ 0 ∧ c ≤ s.dims.length) (hc_l : ∀ b, cL b ≠ 0 ∧ cL b ≤ s.dims.length)
  (hdecl : s.SlotsAt A 0 (oddDecl cc iota)) (hiota : ∀ y, Boxed (litQ cc ^ sortK cc y) (litQ cc) (iota y))

local notation "ev" => Ev (s.mat A) s.rows s.cols

include hB hsl ht

/-- The left side of the empty row evaluates to `η̂`. -/
theorem ev_emptyRow : ev (emptyLhsC (N + s.kdim)) (szL Db.dimU (olc []), 1, etaV Db.F) := by
  refine ev_sizes (ev_eta hB T hsl ht) ?_ rfl
  simp [olc, szL, hB.kdim]

include hcols in
/-- **The terms of a row evaluate to the value of its terms.** -/
theorem ev_rowTerms {i : ℕ} (hi : i < T.rows.length) {dd : RowD} (hdd : T.rows.getD i (Sum.inl ()) = dd)
    (hty : TermsTyped Db.flatCat T.cols T.M (rowCodes cc cL T.cols dd) (T.rowT dd)) :
    ev (sumForm ((List.range T.M).map fun j => (T.cBase N s.kdim + i * T.M + j, N + s.kdim + 6 + (T.rowT dd j).2)))
      (szL Db.dimU (olc (rowCodes cc cL T.cols dd)), 1, termsL Db.flatCat T.cols T.M (rowCodes cc cL T.cols dd)
        (T.rowT dd)) := by
  unfold sumForm termsL
  rw [List.map_map, ← list_sum_range]
  have hne : List.range T.M ≠ [] := by
    simp only [ne_eq, List.range_eq_nil]; exact T.M_pos.ne'
  refine ev_sumTerms (fun j => [(0, T.cBase N s.kdim + i * T.M + j, 0), (0, N + s.kdim + 6 + (T.rowT dd j).2, 0),
      (2, 0, 0)]) _ hne (fun j hj => ?_) (fun j _ => boxed_fmul _ _ _ _ _)
  have hj := List.mem_range.1 hj
  obtain ⟨hc, hb⟩ := hty j hj
  have EC := ev_coef hB T hsl hi hj (by rw [hdd]; exact hb)
  rw [hdd] at EC
  have ECol := ev_col hB T hsl hc
  exact ev_mul EC ECol 0 0

include hc_l hdecl hiota in
/-- The left side of a leaf row evaluates to the encoded literal state of its leaf row. -/
theorem ev_leafRow {l : ℕ} (hl : l < (oddLeafD cc).length) :
    ev (leafLhsC s (litLC cL N s.kdim) (N + s.kdim) ((oddLeafD cc).getD l ([], [])).1
        ((oddLeafD cc).getD l ([], [])).2)
      (szL Db.dimU (olc ((leafWordD cc (some (leafRowOf cc l))).map cL)), 1,
        fmul (szL Db.dimU (olc ((leafWordD cc (some (leafRowOf cc l))).map cL)))
          (litQ cc ^ (leafWordD cc (some (leafRowOf cc l))).length) 1
          (encL Db.flatCat cL T.enc (litQ cc) (etaV Db.F) (leafWordD cc (some (leafRowOf cc l))))
          (leafLit cc iota (some (leafRowOf cc l)))) := by
  obtain ⟨hw, EL⟩ := ev_leaf hdecl hiota hl
  unfold Cols.leafLhsC
  rw [hw]
  exact ev_mul (ev_encLit hB T hsl ht hc_l _) EL 0 0

include hcols hc_l hdecl hiota in
/-- **The row identity of a row of the layout holds** (the row tests). -/
theorem idOK_colRow {i : ℕ} (hi : i < T.rows.length) :
    s.IdOK A ((rowLhs s N s.kdim cc cL T.cols (T.rows.getD i (Sum.inl ()))).1,
      sumForm ((List.range T.M).map fun j =>
        (T.cBase N s.kdim + i * T.M + j, N + s.kdim + 6 + (T.rowT (T.rows.getD i (Sum.inl ())) j).2))) := by
  have hmem : T.rows.getD i (Sum.inl ()) ∈ T.rows := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  generalize hdd : T.rows.getD i (Sum.inl ()) = dd at hmem ⊢
  rcases mem_rowDs hmem with rfl | ⟨a, b, ha, hb, rfl⟩ | ⟨y, a, ha, rfl⟩ | ⟨l, hl, rfl⟩
  · exact Shape.idOK_of_ev (ev_emptyRow hB T hsl ht) (ev_rowTerms hB T hsl ht hcols hi hdd T.empty_typed)
      (congrArg _ T.empty_rel)
  · exact Shape.idOK_of_ev (ev_joinRow hB T hsl ht hcols ha hb)
      (ev_rowTerms hB T hsl ht hcols hi hdd (T.join_typed a ha b hb)) (congrArg _ (T.join_rel a ha b hb))
  · exact Shape.idOK_of_ev (ev_bendRow hB T hsl ht hcols hc_l hdecl y ha)
      (ev_rowTerms hB T hsl ht hcols hi hdd (T.bend_typed y a ha)) (congrArg _ (T.bend_rel y a ha))
  · have hl' : l < (oddLeafD cc).length := by
      simpa [FlatTab.rows] using hl
    exact Shape.idOK_of_ev (ev_leafRow hB T hsl ht hc_l hdecl hiota hl')
      (ev_rowTerms hB T hsl ht hcols hi hdd (T.leaf_typed (leafRowOf cc l)))
      (congrArg _ (T.leaf_rel (leafRowOf cc l)))

include hcols hc_l hdecl hiota in
/-- **The row identities of the layout hold** (`colReq`, the row tests). -/
theorem idOK_colReq : ∀ e ∈ colReq (colLay T s N s.kdim), s.IdOK A e := by
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  obtain ⟨hi, hx⟩ := List.mem_zipIdx' hp
  have hg : T.rows.getD p.2 (Sum.inl ()) = p.1 := by rw [List.getD_eq_getElem _ _ hi, ← hx]
  have h := idOK_colRow hB T hsl ht hcols hc_l hdecl hiota hi
  rw [hg] at h
  exact h

include hcols hc_l hdecl hiota in
/-- **Every further identity of the column part holds** at a shape read in balanced data whose declared slots are
those of the odd branch and whose appended slots are those of a column table (`colEx` at `colLay`). -/
theorem idOK_colEx (hiso : ∀ y, fmul (litQ cc) (litQ cc ^ sortK cc y) (litQ cc)
      (fadj (litQ cc ^ sortK cc y) (litQ cc) (iota y)) (iota y) = fid (litQ cc)) :
    ∀ e ∈ colEx cc s (colLay T s N s.kdim), s.IdOK A e := by
  intro e he
  simp only [colEx, Cols.colIds, List.mem_append, List.mem_singleton, or_assoc] at he
  rcases he with h | h | h | h | h | h | h | h | rfl
  · exact idOK_colReq hB T hsl ht hcols hc_l hdecl hiota e h
  · exact idOK_intwReqW hB T hsl ht hc_l hdecl e h
  · exact idOK_decReqC hB T hsl ht hc_l hdecl hiota e h
  · exact idOK_colFixReq hB T hsl ht hcols e h
  · exact idOK_unitPReq hB T hsl ht hcols e h
  · exact idOK_sortReq hB T hsl ht hc_l e h
  · exact idOK_oddMore hB T hsl ht hcols hdecl hiota hiso e h
  · exact idOK_blkSz hB T hsl ht hcols e h
  · exact idOK_decCol hB T hsl ht hc_l hcols

end Rows

end SymPlGH.Decision.Compile.Bal.OddCol
