module

public import SymPlGH.Decision.Compile.Bal.Graded.Outer
public import SymPlGH.Decision.Compile.Bal.ColsCert
public import SymPlGH.Decision.Compile.Bal.Graded.CheckTest

/-!
# The column shape of a grading part with bridges

See Section 44. With bridges, the problem in column form is the original problem: its
letters are outer letters of the grading part (the carriers `W`, `W^∨` of Section 44 (Theorem 44.2)), and its generators
are the coefficients `B` of the rows and the images of the literal maps. Its checks run at the column shape:

* `Shape.withCats`: a shape with other listed generators; a model of the shape is a model of it (`Model.withCats`);
* `origGens`: the original generators of a layout, read off the layout: the generator of every term of a row, from
  the word of its column to the word of the row, and the generator of every image, between the words of its literal
  words;
* `colShape`: the shape with the outer letters appended and the original generators as its listed generators;
* `origCodes`: the codes of the original words; `gclO`: the letter list of a code list on the letter table;
* `mapOK`: the map tests of the original generators as identities of the letter table (`rdIds`);
* `blkShapeOK`, `blkSzOK`: the checks of the symmetric part of the shape, and the size identities of the layout and
  of the decoding slot at a shape.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal.Graded

namespace Shape

/-- **The shape with other listed generators.** -/
def withCats (s : Shape) (gs : List (List ℕ × List ℕ × ℕ)) : Shape :=
  (s.dims, s.nsym, s.mats, s.swaps, s.remPass, s.bmaps, s.eblocks, s.symGens, gs, s.queries, s.extra, s.kdim,
    s.actL, s.actR)

variable (s : Shape) (gs : List (List ℕ × List ℕ × ℕ))

end Shape

namespace Model

variable {s : Shape} {A : ℕ → FM}

/-- **A model of a shape is a model of the shape with other listed generators.** -/
def withCats (M : Model s A) (gs : List (List ℕ × List ℕ × ℕ)) : Model (s.withCats gs) A where
  C := M.C
  d := M.d
  r := M.r
  Lt := M.Lt
  ol_Lt := M.ol_Lt
  u_eq := M.u_eq
  dim_eq := M.dim_eq
  lact_one := M.lact_one
  ract_one := M.ract_one
  lact_cons := M.lact_cons
  ract_cons := M.ract_cons
  fProgram_single := M.fProgram_single
  fProgram_cons := M.fProgram_cons

end Model

namespace Graded

open Cols

/-! ### The column shape -/

/-- **The original generators of a layout in column form** (Section 43): the generator of every term `(B, r)` of a row,
from the word of the column `r` to the word of the row, and the generator of every image, between the words of its
literal words. -/
def origGens (lay : ColsLayout) : List (List ℕ × List ℕ × ℕ) :=
  (lay.2.2.2.2.flatMap fun r => r.2.2.flatMap fun t =>
    lay.2.1.flatMap fun a => if a.1 = t.2 then [(a.2, r.2.1, t.1)] else []) ++
  lay.2.2.2.1.map fun im => (litCodes lay.1.2.2.2.2 im.2.2.1, litCodes lay.1.2.2.2.2 im.2.2.2, im.1)

/-- **The column shape** of a grading part: the shape with the outer letters appended and the original generators of
the layout as its listed generators. -/
abbrev colShape (s : Shape) (g : GPart) (lay : ColsLayout) : Shape := (s.withOuter g.outer).withCats (origGens lay)

/-- **The original codes of a layout**: the codes of the words of its original generators, of its columns and of its
literal letters. -/
def origCodes (lay : ColsLayout) : List ℕ :=
  (origGens lay).flatMap (fun e => e.1 ++ e.2.1) ++ lay.2.1.flatMap (fun a => a.2) ++
    lay.1.2.2.2.2.flatMap (fun x => x.1)

/-- **The letter list of a code list on the letter table** of a grading part: codes beyond the table read as `0`,
and the empty list as `[0]` (the reference). -/
def gclO (s : Shape) (g : GPart) (l : List ℕ) : List ℕ :=
  if l.length = 0 then [0] else l.map fun c => if c ≤ nO s g then c else 0

/-- The codes of a list are codes of letters of the letter table. -/
def codesIn (s : Shape) (g : GPart) (l : List ℕ) : Bool :=
  l.all fun c => !decide (c = 0) && decide (c ≤ nO s g)

/-- **The map tests of the original generators**: their codes are codes of letters of the letter table, and the
identities of their readings on the letter table (`rdIds`) are further identities. -/
def mapOK (s : Shape) (g : GPart) (lay : ColsLayout) : Bool :=
  (origGens lay).all fun e => codesIn s g (e.1 ++ e.2.1) &&
    (rdIds (ltabOf s g) (olc e.1) (olc e.2.1) e.2.2).all fun x => memE x s.extra

/-- **The checks of the symmetric part of a shape** among the block checks: universal queries, a well formed
symmetric part, a nonzero reference and the symmetric letters among the letters. -/
def blkShapeOK (s : Shape) : Bool :=
  s.univB && s.symOKb && decide (0 < s.kdim) && decide (s.nsym ≤ s.dims.length)

/-- **The size identities of a layout and of its decoding slot** at a shape. -/
def blkSzOK (t : Shape) (lay : ColsLayout) : Bool :=
  (blkSz t lay ++ [colId lay.1.2.1 (t.csz (t.gl' (t.canonG lay.toRows.2.2.1)))]).all fun e => memE e t.extra

/-! ### Facts -/

variable {s : Shape} {g : GPart} {lay : ColsLayout}

/-- The column shape of a grading part has `nO s g` listed letters. -/
theorem colShape_dims_length : (colShape s g lay).dims.length = nO s g := by
  show (s.dims ++ g.outer.map (·.1)).length = _
  simp [nO]

/-- On a list of codes within range, the opened code list `gclO` is the opened letter list `olc`. -/
theorem gclO_eq_olc {l : List ℕ} (h : ∀ c ∈ l, c ≤ nO s g) : gclO s g l = olc l := by
  unfold gclO olc
  by_cases hl : l.length = 0
  · rw [ite_of hl, List.length_eq_zero_iff.1 hl]
    rfl
  · have hne : l ≠ [] := fun e => hl (by rw [e]; rfl)
    rw [ite_of_not hl, ite_of_not hne]
    exact (List.map_congr_left fun c hc => ite_of (h c hc) _ _).trans (List.map_id l)

/-- Every member of the opened code list of `l` is `0` or a member of `l`. -/
theorem gclO_mem {l : List ℕ} {c : ℕ} (h : c ∈ gclO s g l) : c = 0 ∨ c ∈ l := by
  unfold gclO at h
  by_cases hl : l.length = 0
  · rw [ite_of hl, List.mem_singleton] at h
    exact .inl h
  · rw [ite_of_not hl] at h
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 h
    by_cases h' : c' ≤ nO s g
    · rw [ite_of h']
      exact .inr hc'
    · rw [ite_of_not h']
      exact .inl rfl

/-- Every literal code of `X` comes from the code list of some entry of `L`. -/
theorem litCodes_mem {L : List (List ℕ × ℕ)} {X : List ℕ} {c : ℕ} (h : c ∈ litCodes L X) : ∃ x ∈ L, c ∈ x.1 := by
  obtain ⟨i, -, hc⟩ := List.mem_flatMap.1 h
  unfold sortW at hc
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi] at hc
    exact ⟨L[i], List.getElem_mem hi, hc⟩
  · rw [List.getD_eq_default _ _ (by omega)] at hc
    exact absurd hc List.not_mem_nil

/-- The codes of the words of every original generator are original codes of the layout. -/
theorem mem_origCodes_gen {e : List ℕ × List ℕ × ℕ} (he : e ∈ origGens lay) {c : ℕ} (hc : c ∈ e.1 ++ e.2.1) :
    c ∈ origCodes lay :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, hc⟩))

/-- The codes of every column of the layout are original codes of the layout. -/
theorem mem_origCodes_col {a : ℕ × List ℕ} (ha : a ∈ lay.2.1) {c : ℕ} (hc : c ∈ a.2) : c ∈ origCodes lay :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hc⟩))

/-- The codes of every sort word of the layout are original codes of the layout. -/
theorem mem_origCodes_sort {x : List ℕ × ℕ} (hx : x ∈ lay.1.2.2.2.2) {c : ℕ} (hc : c ∈ x.1) :
    c ∈ origCodes lay :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, hc⟩)

/-- A code list passing `codesIn` has nonzero codes at most the number of objects. -/
theorem codesIn_spec {l : List ℕ} (h : codesIn s g l = true) : ∀ c ∈ l, c ≠ 0 ∧ c ≤ nO s g := by
  simp only [codesIn, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  exact h

/-- **The map tests of the original generators** at a passing check. -/
theorem mapOK_spec (h : mapOK s g lay = true) :
    ∀ e ∈ origGens lay, (∀ c ∈ e.1 ++ e.2.1, c ≠ 0 ∧ c ≤ nO s g) ∧
      ∀ x ∈ rdIds (ltabOf s g) (olc e.1) (olc e.2.1) e.2.2, x ∈ s.extra := by
  intro e he
  have h' := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true] at h'
  refine ⟨codesIn_spec h'.1, fun x hx => ?_⟩
  have hx' := List.all_eq_true.1 h'.2 x hx
  simp only [memE, List.any_eq_true, decide_eq_true_eq] at hx'
  obtain ⟨x', hx'', rfl⟩ := hx'
  exact hx''

/-- A shape passing `blkShapeOK` has universal diagram lists, valid symmetric letters, a nonzero
    reference and its symmetric letters among the listed letters. -/
theorem blkShapeOK_spec (h : blkShapeOK s = true) :
    s.univB = true ∧ s.symOKb = true ∧ 0 < s.kdim ∧ s.nsym ≤ s.dims.length := by
  simp only [blkShapeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **The size identities of a passing check** at a shape. -/
theorem blkSzOK_spec {t : Shape} (h : blkSzOK t lay = true) :
    (∀ e ∈ blkSz t lay, e ∈ t.extra) ∧ colId lay.1.2.1 (t.csz (t.gl' (t.canonG lay.toRows.2.2.1))) ∈ t.extra := by
  have hm : ∀ e ∈ blkSz t lay ++ [colId lay.1.2.1 (t.csz (t.gl' (t.canonG lay.toRows.2.2.1)))], e ∈ t.extra :=
    fun e he => by
      have h' := List.all_eq_true.1 h e he
      simp only [memE, List.any_eq_true, decide_eq_true_eq] at h'
      obtain ⟨e', he', rfl⟩ := h'
      exact he'
  exact ⟨fun e he => hm e (List.mem_append_left _ he), hm _ (List.mem_append_right _ List.mem_cons_self)⟩

/-! ### Computability -/

section Comp

open Primrec

/-- Reading the field `symGens` of a shape is primitive recursive. -/
theorem shape_symGens_primrec : Primrec fun s : Shape => s.symGens := by
  unfold Shape.symGens
  exact fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))

/-- The function `Shape.withCats` is primitive recursive. -/
theorem withCats_primrec : Primrec₂ Shape.withCats := by
  have hs : Primrec fun x : Shape × List (List ℕ × List ℕ × ℕ) => x.1 := fst
  exact (pair (Shape.dims_primrec.comp hs) (pair (Shape.nsym_primrec.comp hs) (pair (Shape.mats_primrec.comp hs)
    (pair (Shape.swaps_primrec.comp hs) (pair (Shape.remPass_primrec.comp hs) (pair (Shape.bmaps_primrec.comp hs)
      (pair (Shape.eblocks_primrec.comp hs) (pair (shape_symGens_primrec.comp hs) (pair snd
        (pair (Shape.queries_primrec.comp hs) (pair (Shape.extra_primrec.comp hs) (pair (Shape.kdim_primrec.comp hs)
          (pair (Shape.actL_primrec.comp hs) (Shape.actR_primrec.comp hs)))))))))))))).to₂

/-- The function `Shape.withOuter` is primitive recursive. -/
theorem withOuter_primrec : Primrec₂ Shape.withOuter := by
  have hs : Primrec fun x : Shape × List OuterC => x.1 := fst
  have ho : Primrec fun x : Shape × List OuterC => x.2 := snd
  have hr : Primrec fun x : Shape × List OuterC => List.range (x.1.dims.length + 1) :=
    list_range.comp (succ.comp (list_length.comp (Shape.dims_primrec.comp hs)))
  have hL : Primrec fun x : Shape × List OuterC =>
      (List.range (x.1.dims.length + 1)).map (fun c => x.1.actL.getD c []) ++ x.2.map (·.2.1) :=
    list_append.comp (list_map hr ((list_getD []).comp (Shape.actL_primrec.comp (hs.comp fst)) snd).to₂)
      (list_map ho (fst.comp (snd.comp snd)).to₂)
  have hR : Primrec fun x : Shape × List OuterC =>
      (List.range (x.1.dims.length + 1)).map (fun c => x.1.actR.getD c []) ++ x.2.map (·.2.2) :=
    list_append.comp (list_map hr ((list_getD []).comp (Shape.actR_primrec.comp (hs.comp fst)) snd).to₂)
      (list_map ho (snd.comp (snd.comp snd)).to₂)
  exact (pair (list_append.comp (Shape.dims_primrec.comp hs) (list_map ho (fst.comp snd).to₂))
    (pair (Shape.nsym_primrec.comp hs) (pair (Shape.mats_primrec.comp hs)
    (pair (Shape.swaps_primrec.comp hs) (pair (Shape.remPass_primrec.comp hs) (pair (Shape.bmaps_primrec.comp hs)
      (pair (Shape.eblocks_primrec.comp hs) (pair (shape_symGens_primrec.comp hs) (pair (Shape.catGens_primrec.comp hs)
        (pair (Shape.queries_primrec.comp hs) (pair (Shape.extra_primrec.comp hs) (pair (Shape.kdim_primrec.comp hs)
          (pair hL hR))))))))))))).to₂

/-- The function `origGens` is primitive recursive. -/
theorem origGens_primrec : Primrec origGens := by
  have h3 : Primrec₂ fun (zt : (ColsLayout × ColRow) × (ℕ × ℕ)) (a : ℕ × List ℕ) =>
      if a.1 = zt.2.2 then [(a.2, zt.1.2.2.1, zt.2.1)] else [] :=
    (Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp (snd.comp fst)))
      (list_cons.comp (pair (snd.comp snd) (pair (fst.comp (snd.comp (snd.comp (fst.comp fst))))
        (fst.comp (snd.comp fst)))) (const [])) (const [])).to₂
  have h2 : Primrec₂ fun (z : ColsLayout × ColRow) (t : ℕ × ℕ) =>
      z.1.2.1.flatMap fun a => if a.1 = t.2 then [(a.2, z.2.2.1, t.1)] else [] :=
    (list_flatMap (cl_cols.comp (fst.comp fst)) h3).to₂
  have h1 : Primrec₂ fun (lay : ColsLayout) (r : ColRow) => r.2.2.flatMap fun t =>
      lay.2.1.flatMap fun a => if a.1 = t.2 then [(a.2, r.2.1, t.1)] else [] :=
    (list_flatMap (snd.comp (snd.comp snd)) h2).to₂
  have himg : Primrec₂ fun (lay : ColsLayout) (im : ℕ × ℕ × List ℕ × List ℕ) =>
      (litCodes lay.1.2.2.2.2 im.2.2.1, litCodes lay.1.2.2.2.2 im.2.2.2, im.1) :=
    (pair (litCodes_primrec.comp (cl_L.comp fst) (fst.comp (snd.comp (snd.comp snd))))
      (pair (litCodes_primrec.comp (cl_L.comp fst) (snd.comp (snd.comp (snd.comp snd)))) (fst.comp snd))).to₂
  exact list_append.comp (list_flatMap cl_rows h1) (list_map cl_images himg)

/-- `colShape` is primitive recursive as a function of the tuple of its arguments. -/
theorem colShape_primrec : Primrec fun x : (Shape × GPart) × ColsLayout => colShape x.1.1 x.1.2 x.2 :=
  withCats_primrec.comp (withOuter_primrec.comp (fst.comp fst) (GPart.outer_primrec.comp (snd.comp fst)))
    (origGens_primrec.comp snd)

/-- The function `origCodes` is primitive recursive. -/
theorem origCodes_primrec : Primrec origCodes :=
  list_append.comp (list_append.comp
    (list_flatMap origGens_primrec (list_append.comp (fst.comp snd) (fst.comp (snd.comp snd))).to₂)
    (list_flatMap cl_cols (snd.comp snd).to₂))
    (list_flatMap cl_L (fst.comp snd).to₂)

/-- The function `nO` is primitive recursive. -/
alias nO_primrec := SymPlGH.Decision.Compile.Bal.Graded.pr_nO

/-- `gclO` is primitive recursive as a function of the tuple of its arguments. -/
theorem gclO_primrec : Primrec fun x : (Shape × GPart) × List ℕ => gclO x.1.1 x.1.2 x.2 := by
  have hn : Primrec fun x : (Shape × GPart) × List ℕ => nO x.1.1 x.1.2 := nO_primrec.comp (fst.comp fst) (snd.comp fst)
  have hm : Primrec fun x : (Shape × GPart) × List ℕ => x.2.map fun c => if c ≤ nO x.1.1 x.1.2 then c else 0 :=
    list_map snd (Primrec.ite (nat_le.comp snd (hn.comp fst)) snd (const 0)).to₂
  have h := Primrec.ite (Primrec.eq.comp (list_length.comp snd) (const 0)) (const [0]) hm
  exact h.of_eq fun x => rfl

/-- `codesIn` is primitive recursive as a function of the tuple of its arguments. -/
theorem codesIn_primrec : Primrec fun x : (Shape × GPart) × List ℕ => codesIn x.1.1 x.1.2 x.2 := by
  have hn : Primrec fun x : (Shape × GPart) × List ℕ => nO x.1.1 x.1.2 := nO_primrec.comp (fst.comp fst) (snd.comp fst)
  have hq : Primrec₂ fun (x : (Shape × GPart) × List ℕ) (c : ℕ) => !decide (c = 0) && decide (c ≤ nO x.1.1 x.1.2) :=
    (Primrec.and.comp (Primrec.not.comp (Primrec.eq.decide.comp snd (const 0)))
      (nat_le.decide.comp snd (hn.comp fst))).to₂
  have h := primrec_all snd hq
  exact h.of_eq fun x => rfl

/-- The function `blkShapeOK` is computable. -/
theorem blkShapeOK_computable : Computable blkShapeOK := by
  have h1 := Shape.univB_computable
  have h2 : Computable Shape.symOKb := Prog.symOKb_computable
  have h3 := (nat_lt.decide.comp (const 0) Shape.kdim_primrec).to_comp
  have h4 := (nat_le.decide.comp Shape.nsym_primrec (list_length.comp Shape.dims_primrec)).to_comp
  have h := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3) h4
  exact h.of_eq fun _ => rfl

/-- The size identity of a column at a shape. -/
def colSzId (x : Shape × ColsLayout) (a : ℕ × List ℕ) : List MTok × List MTok :=
  sizeId a.1 (x.1.csz (x.1.gl' (x.1.canonG a.2))) 1

/-- The function `colSzId` is primitive recursive. -/
theorem colSzId_primrec : Primrec₂ colSzId := by
  have h : Primrec fun p : (Shape × ColsLayout) × (ℕ × List ℕ) =>
      sizeId p.2.1 (p.1.1.csz (p.1.1.gl' (p.1.1.canonG p.2.2))) 1 :=
    sizeId_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (csz_primrec.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (glG_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))))) (Primrec.const 1)))
  exact h

set_option maxHeartbeats 400000 in
/-- `blkSz` is primitive recursive as a function of the tuple of its arguments. -/
theorem blkSz_primrec : Primrec fun x : Shape × ColsLayout => blkSz x.1 x.2 := by
  have h1 := Primrec.list_map (f := fun x : Shape × ColsLayout => x.2.2.1) (g := colSzId)
    (cl_cols.comp Primrec.snd) colSzId_primrec
  have h2 : Primrec fun x : Shape × ColsLayout => sizeReq x.1 x.2.toRows :=
    sizeReq_primrec.comp (Primrec.pair Primrec.fst (toRows_primrec.comp Primrec.snd))
  have h := Primrec.list_append.comp h1 h2
  exact h.of_eq fun x => rfl

/-- The size identity of the decoding slot at a shape. -/
def decSzId (x : Shape × ColsLayout) : List MTok × List MTok :=
  colId x.2.1.2.1 (x.1.csz (x.1.gl' (x.1.canonG x.2.toRows.2.2.1)))

set_option maxHeartbeats 1000000 in
/-- The function `decSzId` is primitive recursive. -/
theorem decSzId_primrec : Primrec decSzId := by
  have h : Primrec fun x : Shape × ColsLayout => colId x.2.1.2.1 (x.1.csz (x.1.gl' (x.1.canonG x.2.toRows.2.2.1))) :=
    colId_primrec.comp (cl_dec.comp Primrec.snd) (csz_primrec.comp (Primrec.pair Primrec.fst
      (glG_primrec.comp (Primrec.pair Primrec.fst (lay_word.comp (toRows_primrec.comp Primrec.snd))))))
  exact h

/-- `blkSzOK` is primitive recursive as a function of the tuple of its arguments. -/
theorem blkSzOK_primrec : Primrec fun x : Shape × ColsLayout => blkSzOK x.1 x.2 := by
  have hl : Primrec fun x : Shape × ColsLayout => blkSz x.1 x.2 ++ [decSzId x] :=
    Primrec.list_append.comp blkSz_primrec (Primrec.list_cons.comp decSzId_primrec (Primrec.const []))
  have hq : Primrec₂ fun (x : Shape × ColsLayout) (e : List MTok × List MTok) => memE e x.1.extra :=
    primrec_memE Primrec.snd (Shape.extra_primrec.comp (Primrec.fst.comp Primrec.fst))
  have h := primrec_all hl hq
  exact h.of_eq fun x => rfl

end Comp

end Graded

end SymPlGH.Decision.Compile.Bal
