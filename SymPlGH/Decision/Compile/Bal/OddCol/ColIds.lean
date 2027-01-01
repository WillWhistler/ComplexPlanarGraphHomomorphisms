module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColLay
public import SymPlGH.Decision.Compile.Bal.OrdPal.RowTable
public import SymPlGH.Decision.Compile.Bal.OddPal.Carrier

/-!
# The identities of the column part of a certificate of the odd branch

Section 43 with Theorem 44.2, completeness direction. At a shape read in balanced data
(`BalFacts`: the sizes of the letters, the reference and the flat actions of its basis at every code are those of the
data, and the action slots have the sizes of their letters) whose declared slots are the palette and the encodings of
the sorts (`oddDecl`) and whose appended slots after `N` are those of a column table (`FlatTab.colTl`), every further
identity of the column part at its layout (`colEx` at `colLay`) holds:

* the slots: `η̂`, the encodings of the carriers, the decoding slot, the images of the cups, the columns and the
  coefficients read their values (`ev_eta`, `ev_j`, `ev_dec`, `ev_img`, `ev_col`, `ev_coef`); the encoding tokens of a
  carrier word evaluate to its encoding (`ev_encLit`);
* the identities of the column form: the rows (`idOK_colReq`), the images (`idOK_intwReqW`), the decoding
  (`idOK_decReqC`), the columns fixed by their projections (`idOK_colFixReq`), the unit laws of the projections
  (`idOK_unitPReq`) and the identities of the carriers (`idOK_sortReq`);
* the identities of the branch (`idOK_oddMore`) and the size identities (`idOK_blkSz`), and so every identity of
  `colEx` (`idOK_colEx`).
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

local notation "ucol" => SymPlGH.Decision.Even.unitCol

/-! ### Shapes read in balanced data -/

/-- **A shape read in balanced data** at the matrices `A`: the dimension of the reference, the sizes of the letters
and the flat actions of the basis of the reference at every code are those of the data, and the action slots of the
letters have their sizes. -/
structure BalFacts (Db : BalData) (s : Shape) (A : ℕ → FM) : Prop where
  kdim : Db.F.k = s.kdim
  kpos : 0 < s.kdim
  dim : ∀ g, Db.dim g = s.dim g
  lact : ∀ c, ∀ i < s.kdim, Db.fL [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i))
  ract : ∀ c, ∀ i < s.kdim, Db.fR [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c i))
  actSz : ∀ c ≤ s.dims.length, ActSz s c

namespace BalFacts

variable {Db : BalData} {s : Shape} {A : ℕ → FM} (h : BalFacts Db s A)
include h

/-- **The balanced word category as a model of the shape.** -/
def model : Model s A := Db.model h.kdim h.dim h.lact h.ract

/-- The shape passes the action checks. -/
theorem actionChecks : s.ActionChecks A := Shape.actionChecks_of_balData Db h.kdim h.dim h.lact h.ract

/-- The letter dimensions of the balanced data are those of the shape. -/
theorem dimU (c : ℕ) : Db.dimU c = s.cdim c := by
  rcases c with _ | g
  · exact h.kdim
  · exact h.dim g

/-- The letter dimensions of the balanced data are the dimensions of the shape. -/
theorem dimU_fun : Db.dimU = s.cdim := funext h.dimU

/-- The size of a code list in the balanced data is its size in the shape. -/
theorem szL_eq (l : List ℕ) : szL Db.dimU l = s.csz l := by
  rw [h.dimU_fun]; rfl

/-- The trace slot `i` of the shape is the trace of the `i`-th basis element of the reference. -/
theorem trL_eq {i : ℕ} (hi : i < s.kdim) : s.trL A i = Db.F.τ (Db.F.b ⟨i, by rw [h.kdim]; exact hi⟩) :=
  Shape.trL_of_balData Db h.kdim h.lact hi

/-- The actions on a list of listed codes pass the action check. -/
theorem actOK {l : List ℕ} (hl : ∀ c ∈ l, c ≤ s.dims.length) : ActOK (s := s) l :=
  fun c hc => ⟨h.actSz c (hl c hc), Shape.le_ncode (hl c hc)⟩

end BalFacts

/-! ### The slots of a column table -/

section Slots

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota) (k : ℕ) (t : ℕ → ℂ)

/-- There is one column slot for every column. -/
theorem FlatTab.length_colSlots : T.colSlots.length = T.cols.length := by simp [FlatTab.colSlots]

/-- There is one coefficient slot for each row and each of the `M` coefficients. -/
theorem FlatTab.length_coefSlots : T.coefSlots.length = T.rows.length * T.M := by simp [FlatTab.coefSlots]

/-- The tail of the column slots has `k + 6` fixed slots, one per column and one per coefficient
    slot. -/
theorem FlatTab.length_colTl : (T.colTl k t).length = k + 6 + T.cols.length + T.rows.length * T.M := by
  simp [FlatTab.colTl, FlatTab.tlRest, basisSlots, T.length_colSlots, T.length_coefSlots]
  omega

/-- The column slots past the fixed ones are the remaining slots. -/
theorem FlatTab.colTl_rest (o : ℕ) : (T.colTl k t).getD (k + o) DSlot.empty = (T.tlRest k t).getD o DSlot.empty := by
  unfold FlatTab.colTl
  rw [List.getD_append_right _ _ _ _ (by simp [basisSlots])]
  congr 1
  simp [basisSlots]

/-- The first column slot is the unit slot. -/
theorem FlatTab.colTl_eta : (T.colTl k t).getD k DSlot.empty = etaSlot k t := by
  have h := T.colTl_rest k t 0
  simpa [FlatTab.tlRest] using h

/-- The two slots after the unit slot are the opening slots. -/
theorem FlatTab.colTl_j (b : Bool) : (T.colTl k t).getD (k + 1 + b.toNat) DSlot.empty = T.jSlot b := by
  rw [Nat.add_assoc, T.colTl_rest]
  cases b <;> rfl

/-- The fourth column slot is the decoding slot. -/
theorem FlatTab.colTl_dec : (T.colTl k t).getD (k + 3) DSlot.empty = T.decSlot := by
  rw [T.colTl_rest]; rfl

/-- The image slot of `b` sits at position `k + 4 + b` of the tail of the column slots. -/
theorem FlatTab.colTl_img (b : Bool) : (T.colTl k t).getD (k + 4 + b.toNat) DSlot.empty = T.imgSlot b := by
  rw [Nat.add_assoc, T.colTl_rest]
  cases b <;> rfl

/-- The slot of column `a` holds its column vector with the size of its opened word. -/
theorem FlatTab.colTl_col {a : ℕ} (ha : a < T.cols.length) :
    (T.colTl k t).getD (k + 6 + a) DSlot.empty =
      (szL r.dim (olc (T.cols.getD a ([], 0)).1), 1, none, (T.cols.getD a ([], 0)).2) := by
  rw [show k + 6 + a = k + (6 + a) by omega, T.colTl_rest]
  simp only [FlatTab.tlRest]
  rw [List.getD_append _ _ _ _ (by simp [T.length_colSlots]; omega), List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, show 6 + a - (0 + 1 + 1 + 1 + 1 + 1 + 1) = a by omega]
  rw [List.getD_eq_getElem _ _ (by simp [T.length_colSlots]; exact ha), List.getD_eq_getElem _ _ ha]
  simp [FlatTab.colSlots]

/-- If `i` is below the number of rows and `j < M`, then `i * M + j` is below the number of
    coefficient slots. -/
theorem FlatTab.mul_add_lt {i j : ℕ} (hi : i < T.rows.length) (hj : j < T.M) : i * T.M + j < T.rows.length * T.M :=
  calc i * T.M + j < i * T.M + T.M := by omega
    _ = (i + 1) * T.M := by ring
    _ ≤ T.rows.length * T.M := Nat.mul_le_mul_right _ hi

/-- The coefficient slot of row `i` and coefficient `j` sits at its computed position in the tail
    of the column slots. -/
theorem FlatTab.colTl_coef {i j : ℕ} (hi : i < T.rows.length) (hj : j < T.M) :
    (T.colTl k t).getD (k + 6 + T.cols.length + (i * T.M + j)) DSlot.empty =
      T.coefSlot (T.rows.getD i (Sum.inl ())) j := by
  have hp := T.mul_add_lt hi hj
  rw [show k + 6 + T.cols.length + (i * T.M + j) = k + (6 + T.cols.length + (i * T.M + j)) by omega, T.colTl_rest]
  simp only [FlatTab.tlRest]
  rw [List.getD_append_right _ _ _ _ (by simp [T.length_colSlots]; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil, T.length_colSlots,
    show 6 + T.cols.length + (i * T.M + j) - (0 + 1 + 1 + 1 + 1 + 1 + 1 + T.cols.length) = i * T.M + j by omega]
  rw [List.getD_eq_getElem _ _ (by simp [T.length_coefSlots]; exact hp)]
  simp only [FlatTab.coefSlots, List.getElem_map, List.getElem_range]
  have hM : 0 < T.M := T.M_pos
  rw [show (i * T.M + j) / T.M = i by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hj, Nat.zero_add],
    show (i * T.M + j) % T.M = j by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]]

end Slots

/-! ### Values of the slots -/

section Values

variable {s : Shape} {A : ℕ → FM}

local notation "ev" => Ev (s.mat A) s.rows s.cols

/-- **A placed slot reads its value**, when the value is boxed in its sizes. -/
theorem slot_facts {r : ℕ} {ds : List DSlot} (h : s.SlotsAt A r ds) {j : ℕ} (hj : j < ds.length) {x : DSlot}
    (hx : ds.getD j DSlot.empty = x) (hb : Boxed x.1 x.2.1 x.2.2.2) :
    s.rows (r + j) = x.1 ∧ s.cols (r + j) = x.2.1 ∧ s.mat A (r + j) = x.2.2.2 := by
  rw [List.getD_eq_getElem _ _ hj] at hx
  subst hx
  exact ⟨h.rows hj, h.cols hj, h.mat hj hb⟩

/-- A slot placed among the slots of the shape evaluates to its listed matrix. -/
theorem ev_slot {r : ℕ} {ds : List DSlot} (h : s.SlotsAt A r ds) {j : ℕ} (hj : j < ds.length) {x : DSlot}
    (hx : ds.getD j DSlot.empty = x) (hb : Boxed x.1 x.2.1 x.2.2.2) : ev [(0, r + j, 0)] (x.1, x.2.1, x.2.2.2) := by
  obtain ⟨h1, h2, h3⟩ := slot_facts h hj hx hb
  exact ev_congr (ev_mat _ 0) (by rw [h1, h2, h3])

variable {Db : BalData} (hB : BalFacts Db s A) {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab Db.flatCat (etaV Db.F) cc cL iota) {N : ℕ} {t : ℕ → ℂ}
  (hsl : s.SlotsAt A N (T.colTl s.kdim t))

include hB hsl

omit hB in
/-- The basis columns of the table are the unit columns. -/
theorem basisOK_tab : BasisOK (s := s) (A := A) (basIdx N s.kdim) := by
  refine Shape.basisOK_of_slots fun i hi => ?_
  have e : (basIdx N s.kdim).getD i 0 = N + i := by
    simp [basIdx, List.getD_eq_getElem?_getD, List.getElem?_range hi]
  have hx : (T.colTl s.kdim t).getD i DSlot.empty = DSlot.basis s.kdim i := by
    unfold FlatTab.colTl
    rw [List.getD_append _ _ _ _ (by simp [basisSlots]; exact hi),
      List.getD_eq_getElem _ _ (by simp [basisSlots]; exact hi)]
    simp [basisSlots]
  have hl : i < (T.colTl s.kdim t).length := by rw [T.length_colTl]; omega
  obtain ⟨h1, h2, -⟩ := slot_facts hsl hl hx (Shape.boxed_ucol _ _)
  rw [e]
  refine ⟨h1, h2, ?_⟩
  have := (hsl i hl).2
  rw [List.getElem_eq_getD DSlot.empty, hx] at this
  exact this

omit hB in
/-- **The decoding slot of the column part**: its sizes and its matrix. -/
theorem dec_facts : s.rows (N + s.kdim + 3) = litQ cc * litQ cc ∧
    s.cols (N + s.kdim + 3) = szL Db.dimU (List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false)) ∧
    s.mat A (N + s.kdim + 3) = T.dec := by
  have hl : s.kdim + 3 < (T.colTl s.kdim t).length := by rw [T.length_colTl]; omega
  have h := slot_facts hsl hl (T.colTl_dec s.kdim t) T.dec_boxed
  rw [show N + (s.kdim + 3) = N + s.kdim + 3 by omega] at h
  exact h

omit hB in
/-- **A column slot of the column part**: its sizes and its column. -/
theorem col_facts {a : ℕ} (ha : a < T.cols.length) :
    s.rows (N + s.kdim + 6 + a) = szL Db.dimU (olc (T.cols.getD a ([], 0)).1) ∧ s.cols (N + s.kdim + 6 + a) = 1 ∧
      s.mat A (N + s.kdim + 6 + a) = (T.cols.getD a ([], 0)).2 := by
  have hl : s.kdim + 6 + a < (T.colTl s.kdim t).length := by rw [T.length_colTl]; omega
  have hb := T.col_boxed (T.cols.getD a ([], 0)) (by rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha)
  have h := slot_facts hsl hl (T.colTl_col s.kdim t ha) hb
  rw [show N + (s.kdim + 6 + a) = N + s.kdim + 6 + a by omega] at h
  exact h

variable (ht : ∀ i < s.kdim, t i = s.trL A i)
include ht

/-- The value of `η̂`: the flat unit of the reference. -/
theorem etaSlot_val : (etaSlot s.kdim t).2.2.2 = etaV Db.F := by
  funext i j
  simp only [etaSlot, etaV]
  by_cases h : i < s.kdim ∧ j = 0
  · have h' : i < Db.F.k ∧ j = 0 := ⟨by rw [hB.kdim]; exact h.1, h.2⟩
    simp only [h, h', and_self, ↓reduceIte, ↓reduceDIte]
    rw [ht i h.1, hB.trL_eq h.1]
  · have h' : ¬ (i < Db.F.k ∧ j = 0) := fun h' => h ⟨by rw [← hB.kdim]; exact h'.1, h'.2⟩
    simp only [h, h', ↓reduceIte, ↓reduceDIte]

/-- The slot after the reference block evaluates to the vector `η` of the reference. -/
theorem ev_eta : ev [(0, N + s.kdim, 0)] (s.kdim, 1, etaV Db.F) := by
  have hl : s.kdim < (T.colTl s.kdim t).length := by rw [T.length_colTl]; omega
  have E := ev_slot hsl hl (T.colTl_eta s.kdim t) (boxed_etaSlot _ _)
  rw [etaSlot_val hB T hsl ht] at E
  exact E

/-- The slot `η̂` holds the traces of the left regular matrices of the reference. -/
theorem eta_facts : s.rows (N + s.kdim) = s.kdim ∧ s.cols (N + s.kdim) = 1 ∧
    ∀ i < s.kdim, s.mat A (N + s.kdim) i 0 = s.trL A i := by
  have hl : s.kdim < (T.colTl s.kdim t).length := by rw [T.length_colTl]; omega
  obtain ⟨h1, h2, h3⟩ := slot_facts hsl hl (T.colTl_eta s.kdim t) (boxed_etaSlot _ _)
  refine ⟨h1, h2, fun i hi => ?_⟩
  rw [h3]
  simp [etaSlot, hi, ht i hi]

omit ht in
/-- The encoding slot of a carrier reads its encoding. -/
theorem ev_j (b : Bool) : ev [(0, N + s.kdim + 1 + b.toNat, 0)] (Db.dimU (cL b), litQ cc, T.enc b) := by
  have hl : s.kdim + 1 + b.toNat < (T.colTl s.kdim t).length := by rw [T.length_colTl]; cases b <;> simp <;> omega
  have E := ev_slot hsl hl (T.colTl_j s.kdim t b) (T.enc_boxed b)
  rw [show N + (s.kdim + 1 + b.toNat) = N + s.kdim + 1 + b.toNat by omega] at E
  exact E

omit ht in
/-- The decoding slot reads the decoding. -/
theorem ev_dec : ev [(0, N + s.kdim + 3, 0)] (litQ cc * litQ cc,
    szL Db.dimU (List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false)), T.dec) := by
  obtain ⟨h1, h2, h3⟩ := dec_facts T hsl
  exact ev_congr (ev_mat _ 0) (by rw [h1, h2, h3])

omit ht in
/-- The image slot of a carrier cup reads the image. -/
theorem ev_img (b : Bool) :
    ev [(0, N + s.kdim + 4 + b.toNat, 0)] (szL Db.dimU [cL b, cL (!b)], Db.dimU 0, T.cup b) := by
  have hl : s.kdim + 4 + b.toNat < (T.colTl s.kdim t).length := by rw [T.length_colTl]; cases b <;> simp <;> omega
  have E := ev_slot hsl hl (T.colTl_img s.kdim t b) (T.cup_boxed b)
  rw [show N + (s.kdim + 4 + b.toNat) = N + s.kdim + 4 + b.toNat by omega] at E
  exact E

omit ht in
/-- A column slot reads its column. -/
theorem ev_col {a : ℕ} (ha : a < T.cols.length) :
    ev [(0, N + s.kdim + 6 + a, 0)] (szL Db.dimU (olc (T.cols.getD a ([], 0)).1), 1, (T.cols.getD a ([], 0)).2) := by
  obtain ⟨h1, h2, h3⟩ := col_facts T hsl ha
  exact ev_congr (ev_mat _ 0) (by rw [h1, h2, h3])

omit ht in
/-- A coefficient slot reads its coefficient. -/
theorem ev_coef {i j : ℕ} (hi : i < T.rows.length) (hj : j < T.M)
    (hb : Boxed (T.coefSlot (T.rows.getD i (Sum.inl ())) j).1 (T.coefSlot (T.rows.getD i (Sum.inl ())) j).2.1
      (T.coefSlot (T.rows.getD i (Sum.inl ())) j).2.2.2) :
    ev [(0, T.cBase N s.kdim + i * T.M + j, 0)] ((T.coefSlot (T.rows.getD i (Sum.inl ())) j).1,
      (T.coefSlot (T.rows.getD i (Sum.inl ())) j).2.1, (T.coefSlot (T.rows.getD i (Sum.inl ())) j).2.2.2) := by
  have hp := T.mul_add_lt hi hj
  have hl : s.kdim + 6 + T.cols.length + (i * T.M + j) < (T.colTl s.kdim t).length := by
    rw [T.length_colTl]; omega
  have E := ev_slot hsl hl (T.colTl_coef s.kdim t hi hj) hb
  rw [show N + (s.kdim + 6 + T.cols.length + (i * T.M + j)) = T.cBase N s.kdim + i * T.M + j by
    simp only [FlatTab.cBase]; omega] at E
  exact E

end Values

/-! ### The declared slots -/

section Decl

variable {s : Shape} {A : ℕ → FM} {cc : CycCode} [NeZero cc.2.2.1] {iota : OddSort (2 ^ (cc.1 + 1)) → FM}
  (hdecl : s.SlotsAt A 0 (oddDecl cc iota))

local notation "ev" => Ev (s.mat A) s.rows s.cols

/-- There is one palette slot for each odd generator. -/
theorem length_oddPalSlots : (oddPalSlots cc).length = (oddGens cc).length := by
  simp [oddPalSlots, oddPal]

/-- The odd declarations are the odd generators followed by two per sort. -/
theorem length_oddDecl : (oddDecl cc iota).length = (oddGens cc).length + 2 * 2 ^ (cc.1 + 1) := by
  simp [oddDecl, length_oddPalSlots, oddIotaSlots]

/-- The literal coordinate type has `litQ cc` elements. -/
theorem card_litC : Fintype.card (litC cc) = litQ cc := OrdPal.card_rep _ _

include hdecl

/-- **A palette slot reads the literal state of its generator.** -/
theorem ev_pal {p : ℕ} (hp : p < (oddGens cc).length) :
    ev [(0, p, 0)] (litQ cc ^ ((oddGens cc).getD p .unit).len, 1, palStateD cc p) := by
  have hl : p < (oddDecl cc iota).length := by rw [length_oddDecl]; omega
  have hp' : p < (oddPal cc).length := by simpa [oddPal] using hp
  have hx : (oddDecl cc iota).getD p DSlot.empty =
      (litQ cc ^ ((oddGens cc).getD p .unit).len, 1, some ((oddPal cc)[p]).2.2, palStateD cc p) := by
    unfold oddDecl
    rw [List.getD_append _ _ _ _ (by rw [length_oddPalSlots]; exact hp),
      List.getD_eq_getElem _ _ (by rw [length_oddPalSlots]; exact hp)]
    simp only [oddPalSlots, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    have e1 : (oddPal cc)[p].1 = litQ cc ^ ((oddGens cc).getD p .unit).len := by
      simp only [oddPal, List.getElem_map, oddPalState, litQ, List.getD_eq_getElem _ _ hp, ← pow_mul]
    have e2 : (oddPal cc)[p].2.1 = 1 := by simp only [oddPal, List.getElem_map, oddPalState]
    rw [e1, e2]
  have hb : Boxed (litQ cc ^ ((oddGens cc).getD p .unit).len) 1 (palStateD cc p) := by
    have h := boxed_flat (C := litC cc) ((oddGens cc).getD p .unit).len 0
      (fun ys _ => ogState cc (repDeg cc) ((oddGens cc).getD p .unit) ys)
    rw [card_litC, pow_zero] at h
    exact h
  have E := ev_slot hdecl hl hx hb
  simpa using E

omit hdecl in
/-- A palette slot of a cup generator reads the coordinate cup. -/
theorem palStateD_cup {p : ℕ} (hp : p < (oddGens cc).length) {b : Bool} {u : ℕ}
    (hg : (oddGens cc)[p] = .cup b u) :
    palStateD cc p = flat (C := litC cc) 2 0 fun y _ => pairD (fun _ => (1 : ℂ)) y := by
  unfold palStateD
  rw [List.getD_eq_getElem _ _ hp, hg]
  show flat 2 0 _ = _
  refine flat_congr fun y _ hy _ => ?_
  obtain ⟨a, c, rfl⟩ : ∃ a c, y = [a, c] := by
    match y, hy with
    | [a, c], _ => exact ⟨a, c, rfl⟩
  exact ogState_cup cc (repDeg cc) b u a c

omit hdecl in
/-- The index of the sort of index `i` is `i`. -/
theorem sortIdx_sortOfIdx {i : ℕ} (hi : i < 2 * 2 ^ (cc.1 + 1)) :
    sortIdx (2 ^ (cc.1 + 1)) ((sortOfIdx cc i).1, (sortOfIdx cc i).2.val) = i := by
  unfold sortOfIdx sortIdx
  split_ifs with h
  · simp only [Bool.cond_false, Nat.zero_add]
    exact ZMod.val_cast_of_lt h
  · simp only [Bool.cond_true]
    rw [ZMod.val_cast_of_lt (by omega)]
    omega

omit hdecl in
/-- Decoding the index of a sort gives that sort. -/
theorem sortOfIdx_sortIdx (x : OddSort (2 ^ (cc.1 + 1))) :
    sortOfIdx cc (sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)) = x := by
  obtain ⟨b, u⟩ := x
  have hu : u.val < 2 ^ (cc.1 + 1) := ZMod.val_lt u
  unfold sortOfIdx sortIdx
  cases b
  · simp only [Bool.cond_false, Nat.zero_add, hu, ↓reduceIte, ZMod.natCast_zmod_val]
  · simp only [Bool.cond_true, show ¬ 2 ^ (cc.1 + 1) + u.val < 2 ^ (cc.1 + 1) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, ZMod.natCast_zmod_val]

omit hdecl in
/-- The length of the sort of index `i` is `sortKi` of `i`. -/
theorem sortK_sortOfIdx {i : ℕ} (hi : i < 2 * 2 ^ (cc.1 + 1)) :
    sortK cc (sortOfIdx cc i) = sortKi (2 ^ (cc.1 + 1)) i := by
  unfold sortK
  rw [sortIdx_sortOfIdx hi]

variable (hiota : ∀ y, Boxed (litQ cc ^ sortK cc y) (litQ cc) (iota y))
include hiota

/-- **An encoding slot of a sort reads its encoding.** -/
theorem iota_facts (x : OddSort (2 ^ (cc.1 + 1))) :
    s.rows (iotaSlot cc x) = litQ cc ^ sortK cc x ∧ s.cols (iotaSlot cc x) = litQ cc ∧
      s.mat A (iotaSlot cc x) = iota x := by
  have hi := sortIdx_lt cc x
  have hlen : (oddGensC cc).length = (oddGens cc).length := by
    rw [← map_ofCode_oddGensC cc, List.length_map]
  have hl : (oddGens cc).length + sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val) < (oddDecl cc iota).length := by
    rw [length_oddDecl]; omega
  have hx : (oddDecl cc iota).getD ((oddGens cc).length + sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)) DSlot.empty =
      (litQ cc ^ sortK cc x, litQ cc, none, iota x) := by
    unfold oddDecl
    rw [List.getD_append_right _ _ _ _ (by rw [length_oddPalSlots]; omega), length_oddPalSlots,
      Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp [oddIotaSlots]; exact hi)]
    simp only [oddIotaSlots, List.getElem_map, List.getElem_range, sortOfIdx_sortIdx]
    rfl
  have h := slot_facts hdecl hl hx (hiota x)
  rw [Nat.zero_add] at h
  unfold iotaSlot
  rw [hlen]
  exact h

/-- The slot `ι` of a sort `x` has `q ^ k` rows and `q` columns, with `q` the literal count and `k`
    the length of the sort. -/
theorem iota_sizes : ∀ x, s.rows (iotaSlot cc x) = Fintype.card (litC cc) ^ sortK cc x ∧
    s.cols (iotaSlot cc x) = Fintype.card (litC cc) := fun x => by
  rw [card_litC]
  exact ⟨(iota_facts hdecl hiota x).1, (iota_facts hdecl hiota x).2.1⟩

/-- The encodings of the sorts at the shape are those of the declared slots. -/
theorem sortEM_eq : sortEM cc s A = sortEnc cc iota := by
  funext a
  rcases a with x | e
  · exact (iota_facts hdecl hiota x).2.2
  · exact e.elim

end Decl

/-! ### The carrier cups and the leaves -/

section Leaves

variable {s : Shape} {A : ℕ → FM} {cc : CycCode} [NeZero cc.2.2.1] {iota : OddSort (2 ^ (cc.1 + 1)) → FM}
  (hdecl : s.SlotsAt A 0 (oddDecl cc iota))

local notation "ev" => Ev (s.mat A) s.rows s.cols

omit [NeZero cc.2.2.1] in
/-- The period `2^(t+1)` is at least two. -/
theorem two_le_per : 2 ≤ 2 ^ (cc.1 + 1) :=
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (cc.1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

omit [NeZero cc.2.2.1] in
/-- The state of a cup lies below the period. -/
theorem cupOf_lt (y : Bool) : (cupOf cc y).1 < 2 ^ (cc.1 + 1) := by
  have := two_le_per (cc := cc)
  cases y <;> simp [cupOf]

/-- **The palette slot of a carrier cup holds a cup generator.** -/
theorem cupOf_gen (y : Bool) : (cupOf cc y).1 < (oddGens cc).length ∧
    (oddGens cc).getD (cupOf cc y).1 .unit = .cup false (cupOf cc y).1 := by
  have hu := cupOf_lt (cc := cc) y
  have hk : (cupOf cc y).1 < (oddGens cc).length :=
    lt_of_lt_of_le (by omega) (two_mul_le_length cc)
  refine ⟨hk, ?_⟩
  have hval : (((cupOf cc y).1 : ℕ) : ZMod (2 ^ (cc.1 + 1))).val = (cupOf cc y).1 := ZMod.val_cast_of_lt hu
  have e : genAt cc (cupOf cc y).1 = (0, false, (cupOf cc y).1, 0, []) := by
    have := genAt_cup cc (false, (((cupOf cc y).1 : ℕ) : ZMod (2 ^ (cc.1 + 1))))
    rw [hval] at this
    simpa [sortIdx] using this
  rw [List.getD_eq_getElem _ _ hk, getElem_oddGens cc hk, e]
  rfl

/-- The literal of a cup is the palette state of its index. -/
theorem cupLit_eq (y : Bool) : cupLit cc y = palStateD cc (cupOf cc y).1 := by
  cases y <;> rfl

include hdecl

/-- **The palette slot of a carrier cup reads the literal cup.** -/
theorem ev_cup (y : Bool) : ev [(0, (cupOf cc y).1, 0)] (litQ cc * litQ cc, 1, cupLit cc y) := by
  obtain ⟨hk, hg⟩ := cupOf_gen (cc := cc) y
  have E := ev_pal hdecl hk
  rw [hg] at E
  rw [cupLit_eq]
  exact ev_sizes E (by simp [OGen.len, sq]) rfl

/-- The slot of the cup on `Vᵛ V` reads the coordinate cup (for the nested cups of the bent leaves). -/
theorem cupSlot_facts : s.rows (2 ^ (cc.1 + 1) - 1) = Fintype.card (litC cc) ^ (1 + 0 + 1) ∧
    s.cols (2 ^ (cc.1 + 1) - 1) = Fintype.card (litC cc) ^ 0 ∧
    s.mat A (2 ^ (cc.1 + 1) - 1) = flat (C := litC cc) (1 + 0 + 1) 0 fun y _ => pairD (fun _ => (1 : ℂ)) y := by
  obtain ⟨hk, hg⟩ := cupOf_gen (cc := cc) true
  have E := ev_pal hdecl hk
  rw [hg] at E
  have hgen : (oddGens cc)[(cupOf cc true).1] = .cup false (cupOf cc true).1 := by
    rw [← List.getD_eq_getElem _ OGen.unit hk]; exact hg
  rw [palStateD_cup hk hgen] at E
  have e := ev_unique (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (cupOf cc true).1 0) E
  simp only [Prod.mk.injEq] at e
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 ^ (cc.1 + 1) - 1 = (cupOf cc true).1 from rfl, e.1, card_litC]; simp [OGen.len]
  · rw [show 2 ^ (cc.1 + 1) - 1 = (cupOf cc true).1 from rfl, e.2.1]; simp
  · rw [show 2 ^ (cc.1 + 1) - 1 = (cupOf cc true).1 from rfl, e.2.2]

variable (hiota : ∀ y, Boxed (litQ cc ^ sortK cc y) (litQ cc) (iota y))
include hiota

omit hdecl hiota in
/-- The two numbers of coordinates of a word agree. -/
theorem wsize_eq_diag {L : Type} (nL : L → ℕ) : ∀ X : Word L,
    SymPlGH.Decision.Compile.wsize nL X = SymPlGH.Decision.Diagram.wsize nL X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    simp only [SymPlGH.Decision.Compile.wsize, SymPlGH.Decision.Diagram.wsize, wsize_eq_diag nL X,
      wsize_eq_diag nL Y]

omit hdecl hiota in
/-- There are as many coded generators as generators. -/
theorem length_oddGensC : (oddGensC cc).length = (oddGens cc).length := by
  rw [← map_ofCode_oddGensC cc, List.length_map]

omit hdecl hiota in
/-- The odd leaf declarations are two per odd generator and two per sort. -/
theorem length_oddLeafD : (oddLeafD cc).length = 2 * (oddGens cc).length + 2 * 2 ^ (cc.1 + 1) := by
  simp only [oddLeafD, List.length_append, List.length_map, List.length_range, length_oddGensC]
  ring

omit hdecl hiota in
/-- The leaf entries below the number of generators are the state leaves of the generators. -/
theorem getD_oddLeafD_st {l : ℕ} (hl : l < (oddGens cc).length) :
    (oddLeafD cc).getD l ([], []) =
      leafSt (oddGensC cc).length (2 ^ (cc.1 + 1)) l (genW (2 ^ (cc.1 + 1)) (genAt cc l)) := by
  unfold oddLeafD
  rw [List.getD_append _ _ _ _ (by simp [length_oddGensC]; omega),
    List.getD_append _ _ _ _ (by simp [length_oddGensC]; omega),
    List.getD_eq_getElem _ _ (by simp [length_oddGensC]; omega)]
  simp

omit hdecl hiota in
/-- The second block of leaf entries are the adjoint leaves of the generators. -/
theorem getD_oddLeafD_adj {l : ℕ} (hl : (oddGens cc).length ≤ l) (hl' : l < 2 * (oddGens cc).length) :
    (oddLeafD cc).getD l ([], []) = leafAdj (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc)
      (l - (oddGens cc).length) (genW (2 ^ (cc.1 + 1)) (genAt cc (l - (oddGens cc).length))) := by
  unfold oddLeafD
  rw [List.getD_append _ _ _ _ (by simp [length_oddGensC]; omega),
    List.getD_append_right _ _ _ _ (by simp [length_oddGensC]; omega),
    List.getD_eq_getElem _ _ (by simp [length_oddGensC]; omega)]
  simp [length_oddGensC]

omit hdecl hiota in
/-- The third block of leaf entries are the identity leaves. -/
theorem getD_oddLeafD_id {l : ℕ} (hl : 2 * (oddGens cc).length ≤ l)
    (hl' : l < 2 * (oddGens cc).length + 2 * 2 ^ (cc.1 + 1)) :
    (oddLeafD cc).getD l ([], []) = leafId (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc)
      (l - 2 * (oddGens cc).length) := by
  unfold oddLeafD
  rw [List.getD_append_right _ _ _ _ (by simp [length_oddGensC]; omega),
    List.getD_eq_getElem _ _ (by simp [length_oddGensC]; omega)]
  simp only [List.length_append, List.length_map, List.length_range, length_oddGensC, List.getElem_map,
    List.getElem_range]
  congr 1
  omega

omit hdecl hiota in
/-- The palette state of a generator is its decoded palette state. -/
theorem palState_eq {k : ℕ} (hk : k < (oddGens cc).length) : palState cc ⟨k, hk⟩ = palStateD cc k := by
  unfold palState palStateD
  rw [List.getD_eq_getElem _ _ hk]
  rfl

omit hdecl hiota in
/-- The sort indices of the sorts of a generator form its generator word. -/
theorem palWord_gw {k : ℕ} (hk : k < (oddGens cc).length) :
    ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))).map (fun x => sortIdx (2 ^ (cc.1 + 1)) (x.1, x.2.val)) =
      genW (2 ^ (cc.1 + 1)) (genAt cc k) := by
  have h := genW_wT cc (genAt cc k)
  rw [wlistL_wT', List.map_map, ← getElem_oddGens cc hk] at h
  exact h

omit hdecl hiota in
/-- The number of reference letters of the palette word of a generator is that of its generator
    word. -/
theorem nK_palWord {k : ℕ} (hk : k < (oddGens cc).length) :
    nK cc (palWord cc ⟨k, hk⟩) = nKs (2 ^ (cc.1 + 1)) (genW (2 ^ (cc.1 + 1)) (genAt cc k)) := by
  have h := nK_wT cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))
  rw [palWord_gw hk] at h
  exact h

omit hdecl hiota in
/-- The size of the palette word of a generator is the literal size raised to its length. -/
theorem wsO_palWord {k : ℕ} (hk : k < (oddGens cc).length) :
    SymPlGH.Decision.Diagram.wsize (oddNL cc) (palWord cc ⟨k, hk⟩) = litQ cc ^ ((oddGens cc).getD k .unit).len := by
  unfold palWord
  rw [wsize_wT (fun _ => rfl), OGen.length_zsorts, card_litC, List.getD_eq_getElem _ _ hk]
  rfl

omit hdecl hiota in
/-- **The literal word of a leaf of the column form is the carrier word of its leaf row.** -/
theorem oddLeafD_codes {l : ℕ} (hl : l < (oddLeafD cc).length) :
    ((oddLeafD cc).getD l ([], [])).2 = (leafWordD cc (some (leafRowOf cc l))).map Bool.toNat := by
  rw [length_oddLeafD] at hl
  unfold leafRowOf
  by_cases h1 : l < (oddGens cc).length
  · simp only [h1, ↓reduceDIte]
    rw [getD_oddLeafD_st h1]
    simp only [leafSt, leafWordD, List.map_replicate, Bool.toNat_false, nK_palWord h1]
  · by_cases h2 : l - (oddGens cc).length < (oddGens cc).length
    · simp only [h1, h2, ↓reduceDIte]
      rw [getD_oddLeafD_adj (by omega) (by omega)]
      simp only [leafAdj, leafWordD, List.map_replicate, Bool.toNat_true, nK_palWord h2]
    · simp only [h1, h2, ↓reduceDIte]
      rw [getD_oddLeafD_id (by omega) (by omega)]
      have hK := sortK_sortOfIdx (cc := cc) (i := l - 2 * (oddGens cc).length) (by omega)
      simp only [leafId, leafWordD, List.map_append, List.map_replicate, Bool.toNat_true, Bool.toNat_false, hK]

/-- **The leaf of the encoded state of a palette slot** (`leafSt`): its literal word and its value. -/
theorem ev_leafSt {k : ℕ} (hk : k < (oddGens cc).length) :
    ((oddLeafD cc).getD k ([], [])).2 = (leafWordD cc (some (.inl ⟨k, hk⟩))).map Bool.toNat ∧
      ev ((oddLeafD cc).getD k ([], [])).1 (litQ cc ^ (leafWordD cc (some (.inl ⟨k, hk⟩))).length, 1,
        leafLit cc iota (some (.inl ⟨k, hk⟩))) := by
  refine ⟨?_, ?_⟩
  · have h := oddLeafD_codes (cc := cc) (l := k) (by rw [length_oddLeafD]; omega)
    rwa [leafRowOf, dite_eq_left hk] at h
  · rw [getD_oddLeafD_st hk]
    have EI := ev_iotaTok cc (A := A) (iota_sizes hdecl hiota) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))
    rw [palWord_gw hk, sortEM_eq hdecl hiota] at EI
    have hpw : wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) = palWord cc ⟨k, hk⟩ := rfl
    rw [hpw] at EI
    have EK := ev_pal hdecl hk
    rw [← palState_eq hk, ← wsO_palWord hk] at EK
    have E := ev_mul EI EK 0 0
    have e : (leafSt (oddGensC cc).length (2 ^ (cc.1 + 1)) k (genW (2 ^ (cc.1 + 1)) (genAt cc k))).1 =
        iotaTok (oddGensC cc).length (genW (2 ^ (cc.1 + 1)) (genAt cc k)) ++ [(0, k, 0)] ++ [(2, 0, 0)] := by
      simp [leafSt]
    rw [e]
    refine ev_congr E ?_
    have hG : Boxed (SymPlGH.Decision.Diagram.wsize (oddNL cc) (palWord cc ⟨k, hk⟩)) 1 (palState cc ⟨k, hk⟩) := by
      rw [wsO_palWord hk, palState_eq hk]
      have h := boxed_flat (C := litC cc) ((oddGens cc).getD k .unit).len 0
        (fun ys _ => ogState cc (repDeg cc) ((oddGens cc).getD k .unit) ys)
      rw [card_litC, pow_zero] at h
      exact h
    have hC : Boxed (Fintype.card (litC cc) ^ nK cc (palWord cc ⟨k, hk⟩)) 1
        (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc iota) .empty (palWord cc ⟨k, hk⟩)
          (palState cc ⟨k, hk⟩)) := by
      have h := boxed_oddConj (s := s) (A := A) cc .empty (palWord cc ⟨k, hk⟩) (palState cc ⟨k, hk⟩)
      rw [sortEM_eq hdecl hiota] at h
      exact h.mono rfl (by rw [show nK cc Word.empty = 0 from rfl, pow_zero])
    have hcc := carConj_empty (s := s) (A := A) cc hG
    rw [sortEM_eq hdecl hiota] at hcc
    have hval : leafLit cc iota (some (.inl ⟨k, hk⟩)) =
        carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc iota) .empty (palWord cc ⟨k, hk⟩)
          (palState cc ⟨k, hk⟩) := by
      show bendF (litC cc) 0 (nK cc (palWord cc ⟨k, hk⟩)) (carConj (oddNL cc) (carNL cc) (sortEW cc)
        (sortEnc cc iota) .empty (palWord cc ⟨k, hk⟩) (palState cc ⟨k, hk⟩)) = _
      exact bendF_zero hC
    have hsz : (leafWordD cc (some (.inl ⟨k, hk⟩))).length = nK cc (palWord cc ⟨k, hk⟩) := by
      show (List.replicate _ false).length = _
      rw [List.length_replicate]
    rw [hval, hcc, hsz, wsize_carWord, card_litC]

/-- **The leaf of the bent encoded adjoint of a palette slot** (`leafAdj`): its literal word and its value. -/
theorem ev_leafAdj {l : ℕ} (hl : (oddGens cc).length ≤ l) (hk : l - (oddGens cc).length < (oddGens cc).length) :
    ((oddLeafD cc).getD l ([], [])).2 =
        (leafWordD cc (some (.inr (.inl ⟨l - (oddGens cc).length, hk⟩)))).map Bool.toNat ∧
      ev ((oddLeafD cc).getD l ([], [])).1
        (litQ cc ^ (leafWordD cc (some (.inr (.inl ⟨l - (oddGens cc).length, hk⟩)))).length, 1,
          leafLit cc iota (some (.inr (.inl ⟨l - (oddGens cc).length, hk⟩)))) := by
  refine ⟨?_, ?_⟩
  · have h := oddLeafD_codes (cc := cc) (l := l) (by rw [length_oddLeafD]; omega)
    rwa [leafRowOf, dite_eq_right (by omega), dite_eq_left hk] at h
  rw [getD_oddLeafD_adj hl (by omega)]
  generalize l - (oddGens cc).length = k at hk ⊢
  · have hcup := cupSlot_facts hdecl
    have EI := ev_iotaTok cc (A := A) (iota_sizes hdecl hiota) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))
    rw [palWord_gw hk] at EI
    have hpw : wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) = palWord cc ⟨k, hk⟩ := rfl
    rw [hpw] at EI
    have EK := ev_pal hdecl hk
    rw [← palState_eq hk, ← wsO_palWord hk] at EK
    set X := palWord cc ⟨k, hk⟩ with hX
    set tk := palState cc ⟨k, hk⟩ with htk
    have EF := ev_mul (ev_adj EK 0 0) (ev_adj EI 0 0) 0 0
    have hG : Boxed (Fintype.card (litC cc) ^ 0) (Fintype.card (litC cc) ^ nK cc X)
        (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X .empty
          (fadj (SymPlGH.Decision.Diagram.wsize (oddNL cc) X) 1 tk)) := by
      have h := boxed_oddConj (s := s) (A := A) cc X .empty
        (fadj (SymPlGH.Decision.Diagram.wsize (oddNL cc) X) 1 tk)
      exact h.mono (by rw [show nK cc Word.empty = 0 from rfl]) rfl
    have EF' : ev ([(0, k, 0)] ++ [(4, 0, 0)] ++
        (iotaTok (oddGensC cc).length (genW (2 ^ (cc.1 + 1)) (genAt cc k)) ++ [(4, 0, 0)]) ++ [(2, 0, 0)])
        (Fintype.card (litC cc) ^ 0, Fintype.card (litC cc) ^ nK cc X,
          carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) X .empty
            (fadj (SymPlGH.Decision.Diagram.wsize (oddNL cc) X) 1 tk)) :=
      ev_congr EF (by rw [carConj_toEmpty, wsize_carWord, pow_zero])
    have EB := ev_bendTok cc hcup EF' hG
    have e : (leafAdj (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc) k
        (genW (2 ^ (cc.1 + 1)) (genAt cc k))).1 =
        bendTok (Fintype.card (litC cc)) (2 ^ (cc.1 + 1) - 1) (nK cc X) ([(0, k, 0)] ++ [(4, 0, 0)] ++
          (iotaTok (oddGensC cc).length (genW (2 ^ (cc.1 + 1)) (genAt cc k)) ++ [(4, 0, 0)]) ++ [(2, 0, 0)]) := by
      rw [hX, nK_palWord hk, repCard_eq cc]
      simp [leafAdj]
    rw [e]
    refine ev_congr EB ?_
    rw [sortEM_eq hdecl hiota]
    have hval : leafLit cc iota (some (.inr (.inl ⟨k, hk⟩))) =
        bendF (litC cc) (nK cc X) 0 (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc iota) X .empty
          (fadj (SymPlGH.Decision.Diagram.wsize (oddNL cc) X) 1 tk)) := by
      show bendF (litC cc) (nK cc X) 0 (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc iota) X .empty
        (fadj (SymPlGH.Decision.Compile.wsize (oddNL cc) X) 1 tk)) = _
      rw [wsize_eq_diag]
    have hsz : (leafWordD cc (some (.inr (.inl ⟨k, hk⟩)))).length = nK cc X := by
      show (List.replicate _ true).length = _
      rw [List.length_replicate]
    rw [hval, hsz, card_litC, Nat.add_zero, pow_zero]

/-- **The leaf of the bent encoded identity of a sort** (`leafId`): its literal word and its value. -/
theorem ev_leafId {l : ℕ} (hl : 2 * (oddGens cc).length ≤ l)
    (hl' : l < 2 * (oddGens cc).length + 2 * 2 ^ (cc.1 + 1)) :
    ((oddLeafD cc).getD l ([], [])).2 =
        (leafWordD cc (some (.inr (.inr (sortOfIdx cc (l - 2 * (oddGens cc).length)))))).map Bool.toNat ∧
      ev ((oddLeafD cc).getD l ([], [])).1
        (litQ cc ^ (leafWordD cc (some (.inr (.inr (sortOfIdx cc (l - 2 * (oddGens cc).length)))))).length, 1,
          leafLit cc iota (some (.inr (.inr (sortOfIdx cc (l - 2 * (oddGens cc).length)))))) := by
  refine ⟨?_, ?_⟩
  · have h := oddLeafD_codes (cc := cc) (l := l) (by rw [length_oddLeafD]; omega)
    rwa [leafRowOf, dite_eq_right (by omega), dite_eq_right (by omega)] at h
  rw [getD_oddLeafD_id hl hl']
  set i := l - 2 * (oddGens cc).length with hidef
  have hi : i < 2 * 2 ^ (cc.1 + 1) := by omega
  set y := sortOfIdx cc i with hydef
  have hy : sortIdx (2 ^ (cc.1 + 1)) (y.1, y.2.val) = i := sortIdx_sortOfIdx hi
  have hK : sortK cc y = sortKi (2 ^ (cc.1 + 1)) i := sortK_sortOfIdx hi
  · have hcup := cupSlot_facts hdecl
    obtain ⟨hr, hc, -⟩ := iota_facts hdecl hiota y
    have EJ : ev [(0, iotaSlot cc y, 0)] (Fintype.card (litC cc) ^ sortK cc y, Fintype.card (litC cc),
        s.mat A (iotaSlot cc y)) := ev_sizes (ev_mat _ 0) (by rw [hr, card_litC]) (by rw [hc, card_litC])
    have EF := ev_mul EJ (ev_adj EJ 0 0) 0 0
    have hG : Boxed (Fintype.card (litC cc) ^ sortK cc y) (Fintype.card (litC cc) ^ sortK cc y)
        (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) (.letter (sortO cc y)) (.letter (sortO cc y))
          (fid (Fintype.card (litC cc)))) := by
      have h := boxed_oddConj (s := s) (A := A) cc (.letter (sortO cc y)) (.letter (sortO cc y))
        (fid (Fintype.card (litC cc)))
      rwa [nK_letter] at h
    have EF' : ev ([(0, iotaSlot cc y, 0)] ++ ([(0, iotaSlot cc y, 0)] ++ [(4, 0, 0)]) ++ [(2, 0, 0)])
        (Fintype.card (litC cc) ^ sortK cc y, Fintype.card (litC cc) ^ sortK cc y,
          carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEM cc s A) (.letter (sortO cc y)) (.letter (sortO cc y))
            (fid (Fintype.card (litC cc)))) :=
      ev_congr EF (by rw [carConj_fid_letter])
    have EB := ev_bendTok cc hcup EF' hG
    have hlen : (oddGensC cc).length = (oddGens cc).length := length_oddGensC
    have e : (leafId (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc) i).1 =
        bendTok (Fintype.card (litC cc)) (2 ^ (cc.1 + 1) - 1) (sortK cc y)
          ([(0, iotaSlot cc y, 0)] ++ ([(0, iotaSlot cc y, 0)] ++ [(4, 0, 0)]) ++ [(2, 0, 0)]) := by
      rw [hK, repCard_eq cc]
      simp only [leafId, iotaSlot, hy]
      rfl
    rw [e]
    refine ev_congr EB ?_
    rw [sortEM_eq hdecl hiota]
    have hval : leafLit cc iota (some (.inr (.inr y))) =
        bendF (litC cc) (sortK cc y) (sortK cc y) (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc iota)
          (.letter (sortO cc y)) (.letter (sortO cc y)) (fid (Fintype.card (litC cc)))) := by
      show bendF (litC cc) (sortK cc y) (sortK cc y) (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc iota)
        (.letter (sortO cc y)) (.letter (sortO cc y)) (fid (litQ cc))) = _
      rw [card_litC]
    have hsz : (leafWordD cc (some (.inr (.inr y)))).length = sortK cc y + sortK cc y := by
      show (List.replicate _ true ++ List.replicate _ false).length = _
      rw [List.length_append, List.length_replicate, List.length_replicate]
    rw [hval, hsz, card_litC, pow_zero]

/-- **The leaf rows of the column form read their primitive states**: at every position of `oddLeafD`, the literal
word of the leaf is the carrier word of its leaf row and its tokens evaluate to the literal state of the row. -/
theorem ev_leaf {l : ℕ} (hl : l < (oddLeafD cc).length) :
    ((oddLeafD cc).getD l ([], [])).2 = (leafWordD cc (some (leafRowOf cc l))).map Bool.toNat ∧
      ev ((oddLeafD cc).getD l ([], [])).1
        (litQ cc ^ (leafWordD cc (some (leafRowOf cc l))).length, 1, leafLit cc iota (some (leafRowOf cc l))) := by
  rw [length_oddLeafD] at hl
  unfold leafRowOf
  by_cases h1 : l < (oddGens cc).length
  · simp only [h1, ↓reduceDIte]
    exact ev_leafSt hdecl hiota h1
  · by_cases h2 : l - (oddGens cc).length < (oddGens cc).length
    · simp only [h1, h2, ↓reduceDIte]
      exact ev_leafAdj hdecl hiota (by omega) h2
    · simp only [h1, h2, ↓reduceDIte]
      exact ev_leafId hdecl hiota (by omega) hl

end Leaves


/-! ### The encodings of carrier words -/

/-- The sort word of literal `b` in the literal list is the one-letter word of its code. -/
theorem sortW_litLC (cL : Bool → ℕ) (N k : ℕ) (b : Bool) : sortW (litLC cL N k) b.toNat = [cL b] := by
  cases b <;> rfl

/-- The literal index of `b` in the literal list is `N + k + 1 + b`. -/
theorem sortJ_litLC (cL : Bool → ℕ) (N k : ℕ) (b : Bool) : sortJ (litLC cL N k) b.toNat = N + k + 1 + b.toNat := by
  cases b <;> rfl

/-- The literal codes of a Boolean word in the literal list are the codes of its letters. -/
theorem litCodes_litLC (cL : Bool → ℕ) (N k : ℕ) : ∀ X : List Bool,
    litCodes (litLC cL N k) (X.map Bool.toNat) = X.map cL
  | [] => rfl
  | b :: X => by
    simp only [litCodes, List.map_cons, List.flatMap_cons] at *
    rw [sortW_litLC]
    have h := litCodes_litLC cL N k X
    simp only [litCodes] at h
    rw [h]
    rfl

section Enc

variable {Db : BalData} {s : Shape} {A : ℕ → FM} (hB : BalFacts Db s A) {cc : CycCode} [NeZero cc.2.2.1]
  {cL : Bool → ℕ} {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab Db.flatCat (etaV Db.F) cc cL iota)
  {N : ℕ} {t : ℕ → ℂ} (hsl : s.SlotsAt A N (T.colTl s.kdim t)) (ht : ∀ i < s.kdim, t i = s.trL A i)
  (hc_l : ∀ b, cL b ≠ 0 ∧ cL b ≤ s.dims.length)

local notation "ev" => Ev (s.mat A) s.rows s.cols

include hB hsl ht hc_l

/-- **The encoding tokens of a carrier word evaluate to its encoding** (`encLit`, `encL`). -/
theorem ev_encLit : ∀ X : List Bool,
    ev (encLit s (litLC cL N s.kdim) (N + s.kdim) (X.map Bool.toNat))
      (szL Db.dimU (olc (X.map cL)), litQ cc ^ X.length, encL Db.flatCat cL T.enc (litQ cc) (etaV Db.F) X)
  | [] => by
    have E := ev_eta hB T hsl ht
    refine ev_sizes E ?_ (by simp)
    simp [olc, szL, hB.kdim]
  | [b] => by
    rw [List.map_cons, List.map_nil, encLit_cons, ite_of rfl, sortJ_litLC]
    have E := ev_j hB T hsl b
    refine ev_sizes E ?_ (by simp)
    simp [olc, szL]
  | b :: b' :: X => by
    have hne : (b' :: X).map cL ≠ [] := by simp
    rw [List.map_cons, encLit_cons, ite_of_not (by simp), sortW_litLC, sortJ_litLC, litCodes_litLC]
    have ih := ev_encLit (b' :: X)
    rw [olc_of_ne hne] at ih
    have hcb : ∀ c ∈ [cL b], c ≠ 0 ∧ c ≤ s.dims.length := fun c hc => by
      rw [List.mem_singleton.1 hc]; exact hc_l b
    have hcs : ∀ c ∈ (b' :: X).map cL, c ≠ 0 ∧ c ≤ s.dims.length := fun c hc => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; exact hc_l x
    have hX : hB.model.r.ol (real (gl hB.model.R hB.model.D) (s.canonG [cL b])) = [cL b] := by
      have h := (Cols.ol_canonG (M := hB.model) hcb).1
      rwa [olc_of_ne (by simp)] at h
    have hX' : hB.model.r.ol (real (gl hB.model.R hB.model.D) (s.canonG ((b' :: X).map cL))) = (b' :: X).map cL := by
      have h := (Cols.ol_canonG (M := hB.model) hcs).1
      rwa [olc_of_ne hne] at h
    have hok : ActOK (s := s) ([cL b] ++ (b' :: X).map cL) := hB.actOK fun c hc => by
      rcases List.mem_append.1 hc with hc | hc
      · exact (hcb c hc).2
      · exact (hcs c hc).2
    have Ej : ev [(0, N + s.kdim + 1 + b.toNat, 0)]
        (hB.model.r.osz (real (gl hB.model.R hB.model.D) (s.canonG [cL b])), litQ cc, T.enc b) := by
      refine ev_sizes (ev_j hB T hsl b) ?_ rfl
      show Db.dimU (cL b) = szL hB.model.r.dim (hB.model.r.ol _)
      rw [hX]
      simp only [szL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
      rfl
    have Ei : ev (encLit s (litLC cL N s.kdim) (N + s.kdim) ((b' :: X).map Bool.toNat))
        (hB.model.r.osz (real (gl hB.model.R hB.model.D) (s.canonG ((b' :: X).map cL))),
          litQ cc ^ (b' :: X).length, encL Db.flatCat cL T.enc (litQ cc) (etaV Db.F) (b' :: X)) := by
      refine ev_sizes ih ?_ rfl
      show szL Db.dimU ((b' :: X).map cL) = szL hB.model.r.dim (hB.model.r.ol _)
      rw [hX']
      rfl
    have E := ev_star hB.kpos hX hX' (by simp) hok Ej Ei
    refine ev_congr E (Prod.ext ?_ (Prod.ext ?_ ?_))
    · show szL hB.model.r.dim (hB.model.r.ol _) = _
      rw [hB.model.r.ol_tensor, hX, hX', olc_of_ne (show (b :: b' :: X).map cL ≠ [] by simp)]
      rfl
    · show litQ cc * litQ cc ^ (b' :: X).length = litQ cc ^ (b :: b' :: X).length
      simp only [List.length_cons]
      ring
    · show tensorEnc hB.model.r _ _ (litQ cc) (litQ cc ^ (b' :: X).length) (T.enc b) _ = _
      rw [tensorEnc_eq_starOn, hX, hX']
      rfl

end Enc

end SymPlGH.Decision.Compile.Bal.OddCol
