module

public import SymPlGH.Decision.Even.Open.Readings

/-!
# The readings of the white regions under M2

Lemma 14.8 (the contraction) with Theorem 42.1: M2 changes the white regions only at two places.

* The white face `W` around the vertex `z` loses the two darts of `z`: in its reading the entries of the three darts
  around `z` merge into one entry, the contents of the merged white corner of the new vertex (`seg rg` after the move:
  the old white corner of `x`, the old legs of the interval, the old white corner of `x'`).
* The white face `W₀` before the corner `P_x` gains the cup joining the renamed legs `yf` of the interval (now a
  fringe of the edge `a`) to the strip legs `ys` (at the first white corner of the merged root tree, `seg h`): in the
  entry of the dart `ra` the block `yf ++ ys.reverse` is inserted after the fringes of `a`.

`M2Change dc dc'` records the change of the decorations; `m2_reading_other` and `m2_reading_W` give, for every white
face, either the same reading or the old reading with the block inserted, the latter exactly for the face of `ra`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {D : Type}

/-- **The change of the decorations at M2**: the fringes of the edge `a` gain the renamed interval (legs `yf`), the
white corner `rg` of `x'` becomes the merged white corner `Sm`, and the first white corner `h` of `x` after its root
gains the strip legs `ys` (reversed) before its contents; when `h = rg` (the vertex `x` of degree two) both happen at
`rg`. -/
structure M2Change (dc dc' : Deco D) where
  a : D
  h : D
  rg : D
  yf : List ℕ
  ys : List ℕ
  Sm : List Item
  right' : dc'.right = dc.right
  fringes_other : ∀ e, e ≠ a → dc'.fringeLegs e = dc.fringeLegs e
  fringes_a : dc'.fringeLegs a = dc.fringeLegs a ++ yf
  seg_other : ∀ e, e ≠ h → e ≠ rg → dc'.seg e = dc.seg e
  seg_rg : h ≠ rg → dc'.seg rg = Sm
  seg_h : h ≠ rg → dc'.seg h = ys.reverse.map Sum.inl ++ dc.seg h
  seg_hrg : h = rg → dc'.seg rg = ys.reverse.map Sum.inl ++ Sm

namespace M2Change

variable {dc dc' : Deco D} (m : M2Change dc dc')

/-- The block inserted at M2: the renamed legs of the interval, then the strip legs reversed. -/
def blk : List Item := (m.yf ++ m.ys.reverse).map Sum.inl

/-- An entry away from the edge `a` and the two changed corners is kept. -/
theorem entry_same (w w' : D) (hw : dc.right w ≠ m.a) (h₁ : dc.right w' ≠ m.h) (h₂ : dc.right w' ≠ m.rg) :
    dc'.entry w w' = dc.entry w w' := by
  simp only [Deco.entry, m.right', m.fringes_other _ hw, m.seg_other _ h₁ h₂]

/-- The entry of the dart `ra` (the dart of `x` whose fringes are those of `a`), with the dart `ph` before it (whose
corner is `h`), when `h ≠ rg`: the block is inserted after the fringes of `a`. -/
theorem entry_ra (ra ph : D) (hra : dc.right ra = m.a) (hph : dc.right ph = m.h) (hne : m.h ≠ m.rg) :
    dc.entry ra ph = (dc.fringeLegs m.a).map Sum.inl ++ dc.seg m.h ∧
      dc'.entry ra ph = (dc.fringeLegs m.a).map Sum.inl ++ m.blk ++ dc.seg m.h := by
  refine ⟨by simp only [Deco.entry, hra, hph], ?_⟩
  simp only [Deco.entry, m.right', hra, hph, m.fringes_a, m.seg_h hne, blk, List.map_append, List.map_reverse,
    List.append_assoc]

end M2Change

/-- **The faces other than `W`** (for Lemma 14.8): a white face listed as a cycle of the face walk, not holding the
dart `g` before the removed darts, keeps its reading if it does not hold `ra`, and gains the block in the entry of
`ra`
if it does. When `h ≠ rg` the dart `ph` is the dart of the face walk before `ra` (its corner is `h`); when `h = rg`
(the vertex `x` of degree two) the dart `ra` lies on `W`. -/
theorem m2_reading_other {dc dc' : Deco D} (m : M2Change dc dc') (φ : Equiv.Perm D) {ra ph g : D}
    (hra : dc.right ra = m.a) (hg : dc.right g = m.rg) (hh : m.h ≠ m.rg → dc.right ph = m.h ∧ φ ph = ra)
    (hinv : Function.Involutive dc.right) {L : List D} (hL : IsCycleList φ L) (hgL : g ∉ L)
    (hdeg : m.h = m.rg → ra ∉ L) :
    (ra ∉ L → dc'.reading L = dc.reading L) ∧
      (ra ∈ L → ∃ A B, dc.reading L = A ++ B ∧ dc'.reading L = A ++ m.blk ++ B) := by
  have hpairs := pairsOf_step hL
  have hread : ∀ dd : Deco D, dd.reading L = dd.chain (L.getLast hL.ne_nil) L := by
    intro dd
    simp only [Deco.reading, List.getLast?_eq_some_getLast hL.ne_nil]
  have hsnd : ∀ pr ∈ pairsOf (L.getLast hL.ne_nil) L, pr.2 ∈ L := by
    intro pr hpr
    have h1 := mem_pairsOf_fst hpr
    have := hpairs pr hpr
    exact hL.mem_of_sameCycle h1 ⟨-1, by rw [← this]; simp⟩
  have right_eq : ∀ x y : D, dc.right x = dc.right y → x = y := fun x y e => by
    rw [← hinv x, ← hinv y, e]
  constructor
  · intro hraL
    rw [hread, hread]
    refine Deco.chain_congr_pairs dc dc' _ L fun pr hpr => ?_
    have h1 := mem_pairsOf_fst hpr
    have h2 := hsnd pr hpr
    refine m.entry_same _ _ (fun e => hraL (right_eq _ _ (e.trans hra.symm) ▸ h1)) (fun e => ?_) (fun e => ?_)
    · by_cases hhr : m.h = m.rg
      · exact hgL (right_eq _ _ (e.trans (hhr.trans hg.symm)) ▸ h2)
      obtain ⟨hph, hstep⟩ := hh hhr
      have : pr.2 = ph := right_eq _ _ (e.trans hph.symm)
      exact hraL (by rw [← hstep, ← this, hpairs pr hpr]; exact h1)
    · exact hgL (right_eq _ _ (e.trans hg.symm) ▸ h2)
  · intro hraL
    have hne : m.h ≠ m.rg := fun e => hdeg e hraL
    obtain ⟨hph, hstep⟩ := hh hne
    rw [hread, hread]
    refine Deco.chain_insert_pairs dc dc' ra ((dc.fringeLegs m.a).map Sum.inl) m.blk _ L hraL hL.nodup
      (fun pr hpr hne' => ?_) (fun pr hpr he => ?_)
    · have h1 := mem_pairsOf_fst hpr
      have h2 := hsnd pr hpr
      refine m.entry_same _ _ (fun e => hne' (right_eq _ _ (e.trans hra.symm))) (fun e => ?_) (fun e => ?_)
      · have : pr.2 = ph := right_eq _ _ (e.trans hph.symm)
        exact hne' (by rw [← hpairs pr hpr, this, hstep])
      · exact hgL (right_eq _ _ (e.trans hg.symm) ▸ h2)
    · have h2 : pr.2 = ph := by
        apply φ.injective
        rw [hpairs pr hpr, he, hstep]
      obtain ⟨e₁, e₂⟩ := m.entry_ra ra ph hra hph hne
      refine ⟨dc.seg m.h, ?_, ?_⟩
      · rw [he, h2, e₁]
      · rw [he, h2, e₂]

/-- The second darts of the pairs of a run are its first dart before the run and all but its last dart. -/
theorem mem_pairsOf_snd {p : D} : ∀ {L : List D} {pr : D × D}, pr ∈ pairsOf p L → pr.2 ∈ p :: L.dropLast
  | [], _, h => absurd h List.not_mem_nil
  | [w], pr, h => by
      simp only [pairsOf, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; simp
  | w :: w' :: ws, pr, h => by
      simp only [pairsOf, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := mem_pairsOf_snd (L := w' :: ws) (p := w) (by simpa [pairsOf] using h)
        simp only [List.dropLast_cons_cons, List.mem_cons] at this ⊢
        rcases this with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

/-- The last element of `a :: L` is the last element of `L`, or `a` when `L` is empty. -/
theorem getLast_cons_eq_getD (a : D) : ∀ (L : List D), (a :: L).getLast (List.cons_ne_nil a L) = L.getLast?.getD a
  | [] => rfl
  | b :: L => by
      rw [List.getLast_cons_cons, getLast_cons_eq_getD b L, List.getLast?_cons, Option.getD_some]

/-- The last dart of a list without repetition is not among the darts before it. -/
theorem getLast_not_mem_dropLast {p : D} {L : List D} (hnd : (p :: L).Nodup) (hL : L ≠ []) :
    L.getLast hL ∉ p :: L.dropLast := by
  intro h
  have e := List.dropLast_append_getLast hL
  have hnd' : (p :: (L.dropLast ++ [L.getLast hL])).Nodup := by rw [e]; exact hnd
  rw [← List.cons_append, List.nodup_append] at hnd'
  exact hnd'.2.2 _ h _ (List.mem_singleton_self _) rfl

/-- **The face `W` of M2** (for Lemma 14.8): listed from the dart `rc` of `x'` then the dart `rb` of `z`, it loses these
two darts; its reading is kept when it does not hold `ra`, and gains the block in the entry of `ra` when it does. When
`h ≠ rg` the dart `ph` is the dart of the face walk before `ra` (its corner is `h`); when `h = rg` the vertex `x` has
degree two and `ra` is the dart `lb` after `rb`. -/
theorem m2_reading_W {dc dc' : Deco D} (m : M2Change dc dc') (φ : Equiv.Perm D) {ra ph rc rb lb b c : D}
    (L₄ : List D) (hW : IsCycleList φ (rc :: rb :: lb :: L₄)) (hinv : Function.Involutive dc.right)
    (hra : dc.right ra = m.a) (hh : m.h ≠ m.rg → dc.right ph = m.h ∧ φ ph = ra)
    (hg : dc.right ((lb :: L₄).getLast?.getD lb) = m.rg)
    (hrb : dc.right rb = b) (hrc : dc.right rc = c) (hra_ne : ra ≠ rc ∧ ra ≠ rb)
    (hcase₁ : lb = ra → m.h = m.rg) (hcase₂ : lb ≠ ra → m.h ≠ m.rg)
    (hSm : m.Sm = dc.seg b ++ (dc.fringeLegs b).map Sum.inl ++ dc.seg c ++ (dc.fringeLegs c).map Sum.inl ++
      dc.seg m.rg) :
    (ra ∉ rc :: rb :: lb :: L₄ → dc'.reading (lb :: L₄) = dc.reading (rc :: rb :: lb :: L₄)) ∧
      (ra ∈ rc :: rb :: lb :: L₄ → ∃ A B, dc.reading (rc :: rb :: lb :: L₄) = A ++ B ∧
        dc'.reading (lb :: L₄) = A ++ m.blk ++ B) := by
  have right_eq : ∀ x y : D, dc.right x = dc.right y → x = y := fun x y e => by
    rw [← hinv x, ← hinv y, e]
  set g := (lb :: L₄).getLast?.getD lb with hgdef
  have hnd := hW.nodup
  have hnd₃ : (lb :: L₄).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  -- the pairs of the run after `lb` are steps of the walk and never end at `g`
  have hlast : (rc :: rb :: lb :: L₄).getLast hW.ne_nil = g := by
    rw [hgdef, List.getLast_cons_cons, List.getLast_cons_cons, getLast_cons_eq_getD, List.getLast?_cons,
      Option.getD_some]
  have hpairsW := pairsOf_step hW
  rw [hlast] at hpairsW
  have hsub : ∀ pr ∈ pairsOf lb L₄, pr ∈ pairsOf g (rc :: rb :: lb :: L₄) := by
    intro pr hpr; simp [pairsOf, hpr]
  have hstepL : ∀ pr ∈ pairsOf lb L₄, φ pr.2 = pr.1 := fun pr hpr => hpairsW pr (hsub pr hpr)
  have hnotg : ∀ pr ∈ pairsOf lb L₄, pr.2 ≠ g := by
    intro pr hpr e
    have h2 := mem_pairsOf_snd hpr
    rcases List.eq_nil_or_concat L₄ with h0 | ⟨L', w, hL'⟩
    · subst h0; simp [pairsOf] at hpr
    · rw [List.concat_eq_append] at hL'
      subst hL'
      have hne : L' ++ [w] ≠ [] := by simp
      have hgw : g = w := by simp [hgdef, List.getLast?_cons]
      have := getLast_not_mem_dropLast hnd₃ hne
      simp only [List.getLast_append_singleton] at this
      exact this ((e.trans hgw) ▸ h2)
  -- the entries of the run
  have hrun : ∀ pr ∈ pairsOf lb L₄, pr.1 ≠ ra → dc'.entry pr.1 pr.2 = dc.entry pr.1 pr.2 := by
    intro pr hpr hne
    refine m.entry_same _ _ (fun e => hne (right_eq _ _ (e.trans hra.symm))) (fun e => ?_) (fun e => ?_)
    · by_cases hhr : m.h = m.rg
      · exact hnotg pr hpr (right_eq _ _ (e.trans (hhr.trans hg.symm)))
      obtain ⟨hph, hstep⟩ := hh hhr
      have : pr.2 = ph := right_eq _ _ (e.trans hph.symm)
      exact hne (by rw [← hstepL pr hpr, this, hstep])
    · exact hnotg pr hpr (right_eq _ _ (e.trans hg.symm))
  -- the two readings
  rw [Deco.reading_three, Deco.reading_one]
  have hold : dc.entry lb rb ++ dc.entry rb rc ++ dc.entry rc g =
      (dc.fringeLegs (dc.right lb)).map Sum.inl ++ m.Sm := by
    simp only [Deco.entry, hrb, hrc, hg, hSm, List.append_assoc]
  have hlbg : (lb :: L₄).getLast?.getD lb = g := rfl
  rw [hlbg]
  constructor
  · intro hraW
    have hlb : lb ≠ ra := fun e => hraW (by simp [e])
    have hne := hcase₂ hlb
    have hchain : dc'.chain lb L₄ = dc.chain lb L₄ := Deco.chain_congr_pairs dc dc' lb L₄ fun pr hpr =>
      hrun pr hpr fun e => hraW (by
        have := mem_pairsOf_fst hpr
        simp [← e, this])
    have hent : dc'.entry lb g = (dc.fringeLegs (dc.right lb)).map Sum.inl ++ m.Sm := by
      simp only [Deco.entry, m.right', m.fringes_other _ (fun e => hlb (right_eq _ _ (e.trans hra.symm))), hg,
        m.seg_rg hne]
    rw [hchain, hent, hold]
  · intro hraW
    by_cases hlb : lb = ra
    · -- the vertex `x` of degree two: the block enters the merged entry
      subst hlb
      have heq := hcase₁ rfl
      have hchain : dc'.chain lb L₄ = dc.chain lb L₄ := Deco.chain_congr_pairs dc dc' lb L₄ fun pr hpr =>
        hrun pr hpr fun e => (List.nodup_cons.mp hnd₃).1 (e ▸ mem_pairsOf_fst hpr)
      have hent : dc'.entry lb g = (dc.fringeLegs m.a).map Sum.inl ++ m.blk ++ m.Sm := by
        simp only [Deco.entry, m.right', hra, m.fringes_a, hg, m.seg_hrg heq, M2Change.blk, List.map_append,
          List.map_reverse, List.append_assoc]
      refine ⟨dc.chain lb L₄ ++ (dc.fringeLegs m.a).map Sum.inl, m.Sm, ?_, ?_⟩
      · rw [hold, hra, List.append_assoc]
      · rw [hchain, hent]; simp only [List.append_assoc]
    · have hne := hcase₂ hlb
      obtain ⟨hph, hstep⟩ := hh hne
      have hraL : ra ∈ L₄ := by
        simp only [List.mem_cons] at hraW
        rcases hraW with h | h | h | h
        · exact absurd h hra_ne.1
        · exact absurd h hra_ne.2
        · exact absurd h.symm hlb
        · exact h
      obtain ⟨A, B, h₁, h₂⟩ := Deco.chain_insert_pairs dc dc' ra ((dc.fringeLegs m.a).map Sum.inl) m.blk lb L₄ hraL
        (List.nodup_cons.mp hnd₃).2 hrun (fun pr hpr he => by
          have h2 : pr.2 = ph := by
            apply φ.injective
            rw [hstepL pr hpr, he, hstep]
          obtain ⟨e₁, e₂⟩ := m.entry_ra ra ph hra hph hne
          exact ⟨dc.seg m.h, by rw [he, h2, e₁], by rw [he, h2, e₂]⟩)
      have hent : dc'.entry lb g = (dc.fringeLegs (dc.right lb)).map Sum.inl ++ m.Sm := by
        simp only [Deco.entry, m.right', m.fringes_other _ (fun e => hlb (right_eq _ _ (e.trans hra.symm))), hg,
          m.seg_rg hne]
      refine ⟨A, B ++ ((dc.fringeLegs (dc.right lb)).map Sum.inl ++ m.Sm), ?_, ?_⟩
      · rw [h₁, hold, List.append_assoc]
      · rw [h₂, hent]; simp only [List.append_assoc]

/-! ### The region maps after an insertion -/

/-- **The region map after a cup is inserted**: when the new legs read the first new leg `y` (one of the `n` renamed
legs), the cup of the `n` renamed legs against the `n` strip legs is inserted at its place; otherwise the map is kept. -/
def insertCup (y₀ : Option ℕ) (n : ℕ) (legs : List ℕ) (R : List ℕ → ℂ) : List ℕ → ℂ :=
  match y₀ with
  | none => R
  | some y => if y ∈ legs then SymPlGH.Decision.Even.PlaneMaps.insertF (legs.idxOf y) (2 * n) R (cupLen n) else R

/-- A kept reading without the new leg keeps its map. -/
theorem insertCup_keep (y₀ : Option ℕ) (n : ℕ) (legs : List ℕ) (R : List ℕ → ℂ) (h : ∀ y, y₀ = some y → y ∉ legs) :
    insertCup y₀ n legs R = R := by
  cases y₀ with
  | none => rfl
  | some y => simp only [insertCup, h y rfl, ↓reduceIte]

/-- **The value of a region map at an inserted cup** (for Lemma 14.8: the strip legs and the renamed interval meet in
one white region): with the block `yf ++ ys.reverse` inserted after `A`, the new map reads the old one on the old legs
times the indicator joining `yf` to `ys`. -/
theorem insertCup_value (yf ys : List ℕ) (hlen : yf.length = ys.length) (A B : List Item) (R : List ℕ → ℂ)
    (hA : ∀ y, yf.head? = some y → y ∉ itemLegs A) (ℓ : ℕ → ℕ) :
    insertCup yf.head? yf.length (itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)) R
        ((itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)).map ℓ) =
      R ((itemLegs (A ++ B)).map ℓ) * joinVal yf ys ℓ := by
  cases yf with
  | nil =>
      have hys : ys = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      subst hys
      simp [insertCup, joinVal]
  | cons y rest =>
      have hy : y ∉ itemLegs A := hA y rfl
      have hmem : y ∈ itemLegs (A ++ ((y :: rest) ++ ys.reverse).map Sum.inl ++ B) := by
        rw [itemLegs_append, itemLegs_append, itemLegs_map_inl]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self))
      have hidx : (itemLegs (A ++ ((y :: rest) ++ ys.reverse).map Sum.inl ++ B)).idxOf y = (itemLegs A).length := by
        have := idxOf_insert A B y (rest ++ ys.reverse) hy
        rw [List.cons_append]
        exact this
      simp only [insertCup, List.head?_cons, hmem, ↓reduceIte, hidx]
      have hblk : 2 * (y :: rest).length = ((y :: rest) ++ ys.reverse).length := by
        simp only [List.length_append, List.length_reverse, ← hlen]; ring
      rw [hblk]
      have := insert_cup_value R (cupLen (y :: rest).length) A B ((y :: rest) ++ ys.reverse) ℓ
      rw [this, cupVal_join]

/-! ### The regions of a frame after M2 -/

/-- A face piece with its list moved by `tr`. -/
def Piece.mapFace (tr : List D → List D) : Piece D → Piece D
  | .face ds => .face (tr ds)
  | .tree m t => .tree m t

/-- **The reading change of M2** at the lists of the white faces: each list `L` read anew as `tr L` keeps its reading
when it does not hold `ra`, and gains the block when it does. -/
def ReadChange (dc dc' : Deco D) (tr : List D → List D) (ra : D) (blk : List Item) (L : List D) : Prop :=
  (ra ∉ L → dc'.reading (tr L) = dc.reading L) ∧
    (ra ∈ L → ∃ A B, dc.reading L = A ++ B ∧ dc'.reading (tr L) = A ++ blk ++ B)

variable [DecidableEq D]

/-- One region map after M2: kept, or times the indicator at the face of `ra`. -/
theorem region_factor {dc dc' : Deco D} {tr : List D → List D} {ra : D} (yf ys : List ℕ)
    (hlen : yf.length = ys.length) (w : WRec D)
    (hch : ReadChange dc dc' tr ra ((yf ++ ys.reverse).map Sum.inl) w.ds)
    (hfresh : ∀ n ∈ itemLegs (dc.reading w.ds), n ∉ yf ∧ n ∉ ys) (ℓ ℓ' : ℕ → ℕ)
    (hℓ : ∀ n, n ∉ yf ++ ys → ℓ' n = ℓ n) :
    insertCup yf.head? yf.length (itemLegs (dc'.reading (tr w.ds))) w.R ((itemLegs (dc'.reading (tr w.ds))).map ℓ') =
      w.R ((itemLegs (dc.reading w.ds)).map ℓ) * (if ra ∈ w.ds then joinVal yf ys ℓ' else 1) := by
  have hold : (itemLegs (dc.reading w.ds)).map ℓ' = (itemLegs (dc.reading w.ds)).map ℓ :=
    List.map_congr_left fun n hn => hℓ n (by
      simp only [List.mem_append, not_or]; exact hfresh n hn)
  by_cases hra : ra ∈ w.ds
  · obtain ⟨A, B, h₁, h₂⟩ := hch.2 hra
    rw [h₂, insertCup_value yf ys hlen A B w.R (fun y hy hyA => ?_) ℓ', ← h₁, hold]
    · simp only [hra, ↓reduceIte]
    have : y ∈ yf := by cases yf with
      | nil => simp at hy
      | cons y' r => simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; exact List.mem_cons_self
    exact (hfresh y (by rw [h₁, itemLegs_append]; exact List.mem_append_left _ hyA)).1 this
  · rw [hch.1 hra, insertCup_keep _ _ _ _ (fun y hy hmem => ?_), hold]
    · simp only [hra, ↓reduceIte, mul_one]
    have : y ∈ yf := by cases yf with
      | nil => simp at hy
      | cons y' r => simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; exact List.mem_cons_self
    exact (hfresh y hmem).1 this

/-- A product of factors equal to one off the single list holding a dart. -/
theorem prod_ite_single {α : Type} (f : α → List D) (r : D) (c : ℂ) :
    ∀ (xs : List α), (xs.flatMap f).Nodup →
      (xs.map fun x => if r ∈ f x then c else 1).prod = if ∃ x ∈ xs, r ∈ f x then c else 1
  | [], _ => by simp
  | x :: xs, hnd => by
      rw [List.flatMap_cons, List.nodup_append] at hnd
      rw [List.map_cons, List.prod_cons, prod_ite_single f r c xs hnd.2.1]
      by_cases hx : r ∈ f x
      · have hrest : ¬ ∃ y ∈ xs, r ∈ f y := fun ⟨y, hy, hry⟩ =>
          hnd.2.2 r hx r (List.mem_flatMap.mpr ⟨y, hy, hry⟩) rfl
        simp only [hx, ↓reduceIte, hrest, mul_one, List.mem_cons, exists_eq_or_imp, true_or]
      · simp only [hx, ↓reduceIte, one_mul, List.mem_cons, exists_eq_or_imp, false_or]

/-- **The inner regions after M2**: their product gains the indicator joining the new legs exactly when the dart `ra`
lies on an inner white face. -/
theorem regionProd_m2 {fr fr' : Frame D} {tr : List D → List D} {ra : D} (yf ys : List ℕ)
    (hlen : yf.length = ys.length)
    (hwhites : fr'.whites = fr.whites.map fun w =>
      ⟨tr w.ds, insertCup yf.head? yf.length (itemLegs (fr'.dc.reading (tr w.ds))) w.R⟩)
    (hch : ∀ w ∈ fr.whites, ReadChange fr.dc fr'.dc tr ra ((yf ++ ys.reverse).map Sum.inl) w.ds)
    (hfresh : ∀ w ∈ fr.whites, ∀ n ∈ itemLegs (fr.dc.reading w.ds), n ∉ yf ∧ n ∉ ys)
    (hnd : (fr.whites.flatMap (·.ds)).Nodup) (ℓ ℓ' : ℕ → ℕ) (hℓ : ∀ n, n ∉ yf ++ ys → ℓ' n = ℓ n) :
    fr'.regionProd ℓ' = fr.regionProd ℓ * (if ∃ w ∈ fr.whites, ra ∈ w.ds then joinVal yf ys ℓ' else 1) := by
  unfold Frame.regionProd
  rw [hwhites, List.map_map, ← prod_ite_single (·.ds) ra _ fr.whites hnd, ← List.prod_map_mul]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  exact region_factor yf ys hlen w (hch w hw) (hfresh w hw) ℓ ℓ' hℓ

/-- The reading of one outer piece after M2, read from its mark. -/
theorem pieceReading_change {dc dc' : Deco D} {tr : List D → List D} {ra : D} {blk : List Item}
    (hblk : ∀ x ∈ blk, ∃ n, x = Sum.inl n) (P : Piece D) (m : ℕ)
    (hch : ∀ L, P = .face L → ReadChange dc dc' tr ra blk L)
    (hmark : Sum.inr m ∈ dc.pieceReading P) :
    (ra ∉ (facePieces [P]).flatten → afterMark (dc'.pieceReading (P.mapFace tr)) m = afterMark (dc.pieceReading P) m) ∧
      (ra ∈ (facePieces [P]).flatten → ∃ A B, afterMark (dc.pieceReading P) m = A ++ B ∧
        afterMark (dc'.pieceReading (P.mapFace tr)) m = A ++ blk ++ B) := by
  cases P with
  | tree m' t =>
      simp only [facePieces, List.flatten_nil, List.not_mem_nil, not_false_eq_true, forall_const, false_imp_iff,
        and_true]
      rfl
  | face L =>
      have h := hch L rfl
      simp only [facePieces, List.flatten_cons, List.flatten_nil, List.append_nil, Piece.mapFace,
        Deco.pieceReading] at hmark ⊢
      refine ⟨fun hra => by rw [h.1 hra], fun hra => ?_⟩
      obtain ⟨A, B, h₁, h₂⟩ := h.2 hra
      rw [h₁] at hmark
      have hblk' : Sum.inr m ∉ blk := fun hm => by obtain ⟨n, hn⟩ := hblk _ hm; exact Sum.inl_ne_inr hn.symm
      obtain ⟨A', B', e₁, e₂⟩ := afterMark_insert A B blk m hmark hblk'
      exact ⟨A', B', by rw [h₁, e₁], by rw [h₂, e₂]⟩

/-- **The outer reading after M2**: kept when `ra` lies on no outer face, the block inserted when it does. -/
theorem outerReading_m2 {fr fr' : Frame D} {tr : List D → List D} {ra : D} {blk : List Item}
    (hblk : ∀ x ∈ blk, ∃ n, x = Sum.inl n)
    (hpieces : fr'.pieces = fr.pieces.map (Piece.mapFace tr))
    (hch : ∀ L ∈ facePieces fr.pieces, ReadChange fr.dc fr'.dc tr ra blk L)
    (hnd : (facePieces fr.pieces).flatten.Nodup)
    (hshape : (∃ P, fr.pieces = [P] ∧ Sum.inr markOne ∈ fr.dc.pieceReading P) ∨
      ∃ P₁ P₂, fr.pieces = [P₁, P₂] ∧ Sum.inr markOne ∈ fr.dc.pieceReading P₁ ∧
        Sum.inr markTwo ∈ fr.dc.pieceReading P₂) :
    (ra ∉ (facePieces fr.pieces).flatten → fr'.outerReading = fr.outerReading) ∧
      (ra ∈ (facePieces fr.pieces).flatten → ∃ A B, fr.outerReading = A ++ B ∧ fr'.outerReading = A ++ blk ++ B) := by
  rcases hshape with ⟨P, hP, hm⟩ | ⟨P₁, P₂, hP, hm₁, hm₂⟩
  · have hch' : ∀ L, P = .face L → ReadChange fr.dc fr'.dc tr ra blk L := fun L hL =>
      hch L (by rw [hP, hL]; simp [facePieces])
    have h := pieceReading_change hblk P markOne hch' hm
    simp only [Frame.outerReading, hpieces, hP, List.map_cons, List.map_nil]
    exact h
  · have hch₁ : ∀ L, P₁ = .face L → ReadChange fr.dc fr'.dc tr ra blk L := fun L hL =>
      hch L (by rw [hP, hL]; simp [facePieces])
    have hch₂ : ∀ L, P₂ = .face L → ReadChange fr.dc fr'.dc tr ra blk L := fun L hL =>
      hch L (by rw [hP, hL]; cases P₁ <;> simp [facePieces])
    have h₁ := pieceReading_change hblk P₁ markOne hch₁ hm₁
    have h₂ := pieceReading_change hblk P₂ markTwo hch₂ hm₂
    have hsplit : (facePieces [P₁, P₂]).flatten = (facePieces [P₁]).flatten ++ (facePieces [P₂]).flatten := by
      cases P₁ <;> cases P₂ <;> simp [facePieces]
    rw [hP] at hnd
    simp only [Frame.outerReading, hpieces, hP, List.map_cons, List.map_nil]
    rw [hsplit] at hnd ⊢
    have hnd' := List.nodup_append.mp hnd
    refine ⟨fun hra => ?_, fun hra => ?_⟩
    · rw [h₁.1 fun h => hra (List.mem_append_left _ h), h₂.1 fun h => hra (List.mem_append_right _ h)]
    · rcases List.mem_append.mp hra with hra₁ | hra₂
      · have hn₂ : ra ∉ (facePieces [P₂]).flatten := fun h => hnd'.2.2 ra hra₁ ra h rfl
        obtain ⟨A, B, e₁, e₂⟩ := h₁.2 hra₁
        refine ⟨A, B ++ afterMark (fr.dc.pieceReading P₂) markTwo, ?_, ?_⟩
        · rw [e₁, List.append_assoc]
        · rw [e₂, h₂.1 hn₂]; simp only [List.append_assoc]
      · have hn₁ : ra ∉ (facePieces [P₁]).flatten := fun h => hnd'.2.2 ra h ra hra₂ rfl
        obtain ⟨A, B, e₁, e₂⟩ := h₂.2 hra₂
        refine ⟨afterMark (fr.dc.pieceReading P₁) markOne ++ A, B, ?_, ?_⟩
        · rw [e₁, List.append_assoc]
        · rw [e₂, h₁.1 hn₁]; simp only [List.append_assoc]

omit [DecidableEq D] in
/-- Relabelling the faces of a piece does not change its value. -/
theorem pieceVal_mapFace (Kt : OpenKit) (tr : List D → List D) (P : Piece D) (κ ℓ : ℕ → ℕ) :
    pieceVal Kt (P.mapFace tr) κ ℓ = pieceVal Kt P κ ℓ := by
  cases P <;> rfl

/-- **The outer region after M2**: its content gains the indicator joining the new legs exactly when the dart `ra`
lies on an outer face. -/
theorem outerVal_m2 (Kt : OpenKit) {fr fr' : Frame D} {tr : List D → List D} {ra : D} (yf ys : List ℕ)
    (hlen : yf.length = ys.length)
    (hpieces : fr'.pieces = fr.pieces.map (Piece.mapFace tr))
    (houter : fr'.outerMap = insertCup yf.head? yf.length (itemLegs fr'.outerReading) fr.outerMap)
    (hread : (ra ∉ (facePieces fr.pieces).flatten → fr'.outerReading = fr.outerReading) ∧
      (ra ∈ (facePieces fr.pieces).flatten → ∃ A B, fr.outerReading = A ++ B ∧
        fr'.outerReading = A ++ (yf ++ ys.reverse).map Sum.inl ++ B))
    (hfresh : ∀ n ∈ itemLegs fr.outerReading, n ∉ yf ∧ n ∉ ys)
    (htrees : ∀ P ∈ fr.pieces, ∀ m t, P = .tree m t → ∀ n ∈ t.legs, n ∉ yf ∧ n ∉ ys)
    (κ ℓ ℓ' : ℕ → ℕ) (hℓ : ∀ n, n ∉ yf ++ ys → ℓ' n = ℓ n) :
    fr'.outerVal Kt κ ℓ' =
      fr.outerVal Kt κ ℓ * (if ra ∈ (facePieces fr.pieces).flatten then joinVal yf ys ℓ' else 1) := by
  have hpv : (fr'.pieces.map fun P => pieceVal Kt P κ ℓ').prod = (fr.pieces.map fun P => pieceVal Kt P κ ℓ).prod := by
    rw [hpieces, List.map_map]
    congr 1
    refine List.map_congr_left fun P hP => ?_
    simp only [Function.comp_apply, pieceVal_mapFace]
    cases P with
    | face L => rfl
    | tree m t =>
        simp only [pieceVal]
        exact CTree.val_congr_legs t _ κ fun n hn => hℓ n (by
          simp only [List.mem_append, not_or]; exact htrees _ hP m t rfl n hn)
  have hold : (itemLegs fr.outerReading).map ℓ' = (itemLegs fr.outerReading).map ℓ :=
    List.map_congr_left fun n hn => hℓ n (by simp only [List.mem_append, not_or]; exact hfresh n hn)
  have hyf : ∀ y, yf.head? = some y → y ∈ yf := fun y hy => by
    cases yf with
    | nil => simp at hy
    | cons y' r => simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; exact List.mem_cons_self
  simp only [Frame.outerVal, hpv, houter]
  by_cases hra : ra ∈ (facePieces fr.pieces).flatten
  · obtain ⟨A, B, h₁, h₂⟩ := hread.2 hra
    rw [h₂, insertCup_value yf ys hlen A B fr.outerMap (fun y hy hyA => (hfresh y (by
      rw [h₁, itemLegs_append]; exact List.mem_append_left _ hyA)).1 (hyf y hy)) ℓ', ← h₁, hold]
    simp only [hra, ↓reduceIte]
    ring
  · rw [hread.1 hra, insertCup_keep _ _ _ _ (fun y hy hmem => (hfresh y hmem).1 (hyf y hy)), hold]
    simp only [hra, ↓reduceIte, mul_one]

/-- **The regions after M2** (for Lemma 14.8): the product of the inner region maps and the outer content gains exactly
the indicator joining the renamed legs of the interval to the strip legs, the dart `ra` lying on exactly one white
face. -/
theorem regions_m2 (Kt : OpenKit) {fr fr' : Frame D} {ra : D} (yf ys : List ℕ) (κ ℓ ℓ' : ℕ → ℕ)
    (hin : fr'.regionProd ℓ' = fr.regionProd ℓ * (if ∃ w ∈ fr.whites, ra ∈ w.ds then joinVal yf ys ℓ' else 1))
    (hout : fr'.outerVal Kt κ ℓ' =
      fr.outerVal Kt κ ℓ * (if ra ∈ (facePieces fr.pieces).flatten then joinVal yf ys ℓ' else 1))
    (hone : (∃ w ∈ fr.whites, ra ∈ w.ds) ↔ ra ∉ (facePieces fr.pieces).flatten) :
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' = fr.regionProd ℓ * fr.outerVal Kt κ ℓ * joinVal yf ys ℓ' := by
  rw [hin, hout]
  by_cases h : ∃ w ∈ fr.whites, ra ∈ w.ds
  · have h' : ra ∉ (facePieces fr.pieces).flatten := hone.mp h
    simp only [h, h', ↓reduceIte, mul_one]
    ring
  · have h' : ra ∈ (facePieces fr.pieces).flatten := by
      by_contra hc; exact h (hone.mpr hc)
    simp only [h, h', ↓reduceIte, mul_one]
    ring

end SymPlGH.Decision.Even.Open
