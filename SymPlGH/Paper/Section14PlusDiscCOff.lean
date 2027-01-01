module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The coordinates of the positions of the term of a disc, by a stack of frames (proof of Lemma 14.36)

The coordinate `offAt E p` and the number of labels `subArity E p` of the expansion `E` of the term of a disc are
computed without the expansion: every position of a composite carries its coordinate relative to the composite and the
number of labels of its part (a *table*, `coFr`), and the table of a composite is joined from the tables of its two arms
(`coJoin`). The numbers of labels of the atoms and of the identities are given (`aA`, `iA`).

The table of the term of a disc is left on a stack by a list of elementary operations (`coDOps`): push a leaf, join the
two top frames as a composition or a tensor product, swap the two top frames (`coStep`, `coDOps_run`). Read at a position,
the table gives the coordinate and the number of labels of the part at that position (`coLook_tFr`); at the numbers of
labels of the expansions of the atoms and identities they are `offAt` and `subArity` of the expansion
(`coFr_expand`, `coLook_expand`).

* `COffEnt`, `COffFrame`, `COffOp`, `coLeaf`, `coJoin`, `coStep`: the tables and the operations;
* `coFr`, `coTOps`, `coDOps`, `coBOps`: **the table of a composite and the operations leaving the table of a disc**;
* `coDOps_run`: the operations of a disc leave the table of its term on the stack;
* `coLook_tFr`: the table read at a position;
* `coLook_expand`: **at the expansion of the flattened term, the table read at a position is `offAt` and `subArity`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record

/-! ## Tables and operations -/

/-- **An entry of a table**: a position, the coordinate of its part, the number of labels of its part. -/
abbrev COffEnt : Type := List Step × ℕ × ℕ

/-- **A frame**: the number of labels of a composite and its table. -/
abbrev COffFrame : Type := ℕ × List COffEnt

/-- **An operation on the stack**: a tag (`0` push a leaf with the given number of labels, `1` join as a composition,
`2` join as a tensor product, `3` swap) and a number. -/
abbrev COffOp : Type := ℕ × ℕ

/-- An entry moved into an arm at the step `s`, its coordinate shifted by `k`. -/
def coShift (s : Step) (k : ℕ) (e : COffEnt) : COffEnt := (s :: e.1, e.2.1 + k, e.2.2)

/-- The frame of a leaf with `n` labels. -/
def coLeaf (n : ℕ) : COffFrame := (n, [([], 0, n)])

/-- **The frame of a composition or tensor product** of two frames: one label of its own, then the labels of the
first arm, then those of the second. -/
def coJoin (sl sr : Step) (F G : COffFrame) : COffFrame :=
  (1 + F.1 + G.1, ([], 0, 1 + F.1 + G.1) :: (F.2.map (coShift sl 1) ++ G.2.map (coShift sr (1 + F.1))))

/-- The empty frame. -/
def coNil : COffFrame := (0, [])

/-- **One operation on the stack.** -/
def coStep (s : List COffFrame) (o : COffOp) : List COffFrame :=
  if o.1 = 0 then coLeaf o.2 :: s
  else if o.1 = 1 then coJoin .compL .compR (s.headD coNil) (s.tail.headD coNil) :: s.tail.tail
  else if o.1 = 2 then coJoin .tens_l .tens_r (s.headD coNil) (s.tail.headD coNil) :: s.tail.tail
  else if o.1 = 3 then s.tail.headD coNil :: s.headD coNil :: s.tail.tail
  else s

/-- The operations push, composition, tensor product, swap. -/
abbrev coPush (n : ℕ) : COffOp := (0, n)
abbrev coCompOp : COffOp := (1, 0)
abbrev coTensOp : COffOp := (2, 0)
abbrev coSwapOp : COffOp := (3, 0)

theorem coStep_push (s : List COffFrame) (n : ℕ) : coStep s (coPush n) = coLeaf n :: s := by simp [coStep]

theorem coStep_comp (F G : COffFrame) (s : List COffFrame) : coStep (F :: G :: s) coCompOp = coJoin .compL .compR F G :: s := by
  simp [coStep]

theorem coStep_tens (F G : COffFrame) (s : List COffFrame) : coStep (F :: G :: s) coTensOp = coJoin .tens_l .tens_r F G :: s := by
  simp [coStep]

theorem coStep_swap (F G : COffFrame) (s : List COffFrame) : coStep (F :: G :: s) coSwapOp = G :: F :: s := by
  simp [coStep]

/-! ## The table of a composite and of a disc -/

section Tables

variable {W A : Type} (K : Kinds W A) (aA : A → ℕ) (iA : List W → ℕ)

/-- **The frame of a composite**: its number of labels and its table, from the numbers of labels of its atoms and its
identities. -/
def coFr : Term W A → COffFrame
  | .atom a => coLeaf (aA a)
  | .ident w => coLeaf (iA w)
  | .comp f g => coJoin .compL .compR (coFr f) (coFr g)
  | .tensor f g => coJoin .tens_l .tens_r (coFr f) (coFr g)

/-- The operations leaving the frame of a composite. -/
def coTOps : Term W A → List COffOp
  | .atom a => [coPush (aA a)]
  | .ident w => [coPush (iA w)]
  | .comp f g => coTOps g ++ coTOps f ++ [coCompOp]
  | .tensor f g => coTOps g ++ coTOps f ++ [coTensOp]

/-- The operations of a wrap, round the frames of its crossings and of its disc. -/
def coWrapOps (a c v x : ℕ) : List COffOp :=
  [coSwapOp, coPush v, coSwapOp, coTensOp, coPush x, coTensOp, coSwapOp, coPush v, coSwapOp, coTensOp, coCompOp, coPush c, coPush a, coTensOp, coCompOp]

/-- The operations of a pairing, round the frame of its disc. -/
def coPairOps (l a r : ℕ) : List COffOp := [coPush r, coPush a, coTensOp, coPush l, coTensOp, coSwapOp, coCompOp]

/-- The operations of a bending into the front, round the frame of its disc. -/
def coBendFrontOps (a c v : ℕ) : List COffOp := [coPush v, coSwapOp, coTensOp, coPush c, coPush a, coTensOp, coCompOp]

mutual
/-- **The operations leaving the frame of the term of a disc.** -/
def coDOps : Disc W A → List COffOp
  | .local _ none b => coBOps b
  | .local _ (some l) b => coBOps b ++ coTOps aA iA l ++ [coCompOp]
  | .wrap p X chi d => coDOps d ++ coTOps aA iA chi ++ coWrapOps (iA p) (aA (K.cup X)) (iA (dualStr K X)) (iA X)
  | .bend X => [coPush (aA (K.cup X))]
  | .pairing d L _ R a => coDOps d ++ coPairOps (iA L) (aA a) (iA R)
  | .bendFront p d X => coDOps d ++ coBendFrontOps (iA p) (aA (K.cup X)) (iA (dualStr K X))

/-- The operations leaving the frame of the term of a construction (C1). -/
def coBOps : Body W A → List COffOp
  | .nil => [coPush (iA [])]
  | .disc d r => coBOps r ++ coDOps d ++ [coTensOp]
  | .leg w r => coBOps r ++ [coPush (iA w), coTensOp]
end

theorem coTOps_run : ∀ (t : Term W A) (s : List COffFrame), (coTOps aA iA t).foldl coStep s = coFr aA iA t :: s
  | .atom a, s => coStep_push s _
  | .ident w, s => coStep_push s _
  | .comp f g, s => by
      rw [coTOps, List.foldl_append, List.foldl_append, coTOps_run g, coTOps_run f]
      exact coStep_comp _ _ _
  | .tensor f g, s => by
      rw [coTOps, List.foldl_append, List.foldl_append, coTOps_run g, coTOps_run f]
      exact coStep_tens _ _ _

mutual
/-- **The operations of a disc leave the frame of its term on the stack.** -/
theorem coDOps_run : ∀ (d : Disc W A) (s : List COffFrame), (coDOps K aA iA d).foldl coStep s = coFr aA iA (d.term K) :: s
  | .local _ none b, s => by rw [coDOps, coBOps_run b s, Disc.term]
  | .local _ (some l) b, s => by
      rw [coDOps, List.foldl_append, List.foldl_append, coBOps_run b s, coTOps_run, Disc.term]
      exact coStep_comp _ _ _
  | .wrap p X chi d, s => by
      rw [coDOps, List.foldl_append, List.foldl_append, coDOps_run d s, coTOps_run, Disc.term]
      simp only [coWrapOps, List.foldl_cons, List.foldl_nil, coStep_swap, coStep_push, coStep_tens, coStep_comp, coFr]
  | .bend X, s => by rw [coDOps, Disc.term]; exact coStep_push s _
  | .pairing d L _ R a, s => by
      rw [coDOps, List.foldl_append, coDOps_run d s, Disc.term]
      simp only [coPairOps, List.foldl_cons, List.foldl_nil, coStep_swap, coStep_push, coStep_tens, coStep_comp, coFr]
  | .bendFront p d X, s => by
      rw [coDOps, List.foldl_append, coDOps_run d s, Disc.term]
      simp only [coBendFrontOps, List.foldl_cons, List.foldl_nil, coStep_swap, coStep_push, coStep_tens, coStep_comp, coFr]

/-- The operations of a construction (C1) leave the frame of its term on the stack. -/
theorem coBOps_run : ∀ (b : Body W A) (s : List COffFrame), (coBOps K aA iA b).foldl coStep s = coFr aA iA (b.term K) :: s
  | .nil, s => by rw [coBOps, Body.term]; exact coStep_push s _
  | .disc d r, s => by
      rw [coBOps, List.foldl_append, List.foldl_append, coBOps_run r s, coDOps_run d, Body.term]
      exact coStep_tens _ _ _
  | .leg w r, s => by
      rw [coBOps, List.foldl_append, coBOps_run r s, Body.term]
      simp only [List.foldl_cons, List.foldl_nil, coStep_push, coStep_tens, coFr]
end

/-! ## The table read at a position -/

/-- **The table read at a position**: the coordinate and the number of labels of the entry at the position. -/
def coLook (p : List Step) (F : COffFrame) : Option (ℕ × ℕ) :=
  (F.2.find? fun e => decide (e.1 = p)).map Prod.snd

/-- The coordinate of the part at a position, from the numbers of labels of the atoms and the identities. -/
def coOff : Term W A → List Step → ℕ
  | .comp f _, .compL :: p => 1 + coOff f p
  | .comp f g, .compR :: p => 1 + (coFr aA iA f).1 + coOff g p
  | .tensor f _, .tens_l :: p => 1 + coOff f p
  | .tensor f g, .tens_r :: p => 1 + (coFr aA iA f).1 + coOff g p
  | _, _ => 0

private theorem coFind_shift_same (s : Step) (k : ℕ) (q : List Step) (l : List COffEnt) :
    ((l.map (coShift s k)).find? fun e => decide (e.1 = s :: q)) =
      (l.find? fun e => decide (e.1 = q)).map (coShift s k) := by
  rw [List.find?_map]
  congr 1
  congr 1
  funext e
  simp [coShift]

private theorem coFind_shift_other {s s' : Step} (h : s' ≠ s) (k : ℕ) (q : List Step) (l : List COffEnt) :
    ((l.map (coShift s' k)).find? fun e => decide (e.1 = s :: q)) = none := by
  rw [List.find?_eq_none]
  intro e he
  obtain ⟨e', -, rfl⟩ := List.mem_map.mp he
  simp [coShift, h]

private theorem coLook_join_left {sl sr : Step} (h : sr ≠ sl) (F G : COffFrame) (q : List Step) :
    coLook (sl :: q) (coJoin sl sr F G) = (coLook q F).map fun x => (x.1 + 1, x.2) := by
  simp only [coLook, coJoin, List.find?_cons, List.find?_append, coFind_shift_same, coFind_shift_other h]
  simp only [reduceCtorEq, decide_false, Option.or_none, Option.map_map]
  rfl

private theorem coLook_join_right {sl sr : Step} (h : sl ≠ sr) (F G : COffFrame) (q : List Step) :
    coLook (sr :: q) (coJoin sl sr F G) = (coLook q G).map fun x => (x.1 + (1 + F.1), x.2) := by
  simp only [coLook, coJoin, List.find?_cons, List.find?_append, coFind_shift_same, coFind_shift_other h]
  simp only [reduceCtorEq, decide_false, Option.none_or, Option.map_map]
  rfl

private theorem coLook_join_nil (sl sr : Step) (F G : COffFrame) :
    coLook [] (coJoin sl sr F G) = some (0, 1 + F.1 + G.1) := by
  simp [coLook, coJoin]

private theorem coLook_join_bad {sl sr s : Step} (hl : s ≠ sl) (hr : s ≠ sr) (F G : COffFrame) (q : List Step) :
    coLook (s :: q) (coJoin sl sr F G) = none := by
  simp only [coLook, coJoin, List.find?_cons, List.find?_append, coFind_shift_other (Ne.symm hl),
    coFind_shift_other (Ne.symm hr)]
  simp

/-- **The table of a composite read at a position**: at a position of a part, its coordinate and its number of
labels; nothing elsewhere. -/
theorem coLook_tFr : ∀ (t : Term W A) (p : List Step),
    coLook p (coFr aA iA t) = (t.sub p).map fun u => (coOff aA iA t p, (coFr aA iA u).1)
  | .atom a, [] => by simp [coLook, coFr, coLeaf, Term.sub, coOff]
  | .ident w, [] => by simp [coLook, coFr, coLeaf, Term.sub, coOff]
  | .comp f g, [] => by rw [coFr, coLook_join_nil]; rfl
  | .tensor f g, [] => by rw [coFr, coLook_join_nil]; rfl
  | .atom a, s :: q => by simp [coLook, coFr, coLeaf, Term.sub]
  | .ident w, s :: q => by simp [coLook, coFr, coLeaf, Term.sub]
  | .comp f g, s :: q => by
      cases s with
      | compL =>
          rw [coFr, coLook_join_left (by decide), coLook_tFr f q, Option.map_map]
          simp only [Term.sub, coOff]
          congr 1; funext u; simp only [Function.comp_apply, Prod.mk.injEq, and_true]; omega
      | compR =>
          rw [coFr, coLook_join_right (by decide), coLook_tFr g q, Option.map_map]
          simp only [Term.sub, coOff]
          congr 1; funext u; simp only [Function.comp_apply, Prod.mk.injEq, and_true]; omega
      | tens_l => rw [coFr, coLook_join_bad (by decide) (by decide)]; rfl
      | tens_r => rw [coFr, coLook_join_bad (by decide) (by decide)]; rfl
  | .tensor f g, s :: q => by
      cases s with
      | tens_l =>
          rw [coFr, coLook_join_left (by decide), coLook_tFr f q, Option.map_map]
          simp only [Term.sub, coOff]
          congr 1; funext u; simp only [Function.comp_apply, Prod.mk.injEq, and_true]; omega
      | tens_r =>
          rw [coFr, coLook_join_right (by decide), coLook_tFr g q, Option.map_map]
          simp only [Term.sub, coOff]
          congr 1; funext u; simp only [Function.comp_apply, Prod.mk.injEq, and_true]; omega
      | compL => rw [coFr, coLook_join_bad (by decide) (by decide)]; rfl
      | compR => rw [coFr, coLook_join_bad (by decide) (by decide)]; rfl

end Tables

/-! ## The table at the expansion of the flattened term -/

section Expand

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (X : CompressedExpansion P.R.signature)
  (ws' : WordProgram)

/-- The number of labels of the expansion of a part. -/
def coPieceAr (a : Section14Composite.Piece P) : ℕ := arityC ws' X a.expr

/-- The number of labels of the expansion of the identity of a string. -/
def coIdentAr (w : Word) : ℕ := arityC ws' X (flatten Cat ws (.ident w))

variable {Cat ws X ws'}

/-- **At the expansion of a flattened composite**, the frame has its number of labels, and at every position of a
part the coordinate of the part is `offAt` and its number of labels is `subArity`. -/
theorem coFr_expand : ∀ (t : Term Letter (Section14Composite.Piece P)) {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws' (flatten Cat ws t) = some (E, ps) →
      (coFr (coPieceAr X ws') (coIdentAr Cat ws X ws') t).1 = Expr.arity E.2.2 ∧
      ∀ p u, t.sub p = some u → coOff (coPieceAr X ws') (coIdentAr Cat ws X ws') t p = offAt E.2.2 p ∧
        (coFr (coPieceAr X ws') (coIdentAr Cat ws X ws') u).1 = subArity E.2.2 p
  | .atom a, E, ps, h => by
      refine ⟨by simp only [coFr, coLeaf, coPieceAr]; exact arityC_eq ws' (by simpa [flatten] using h), ?_⟩
      intro p u hp
      cases p with
      | nil =>
          simp only [Term.sub, Option.some.injEq] at hp; subst hp
          refine ⟨by simp [coOff, offAt_nil], ?_⟩
          simp only [coFr, coLeaf, coPieceAr, subArity_nil]; exact arityC_eq ws' (by simpa [flatten] using h)
      | cons s q => simp [Term.sub] at hp
  | .ident w, E, ps, h => by
      refine ⟨by simp only [coFr, coLeaf, coIdentAr]; exact arityC_eq ws' h, ?_⟩
      intro p u hp
      cases p with
      | nil =>
          simp only [Term.sub, Option.some.injEq] at hp; subst hp
          refine ⟨by simp [coOff, offAt_nil], ?_⟩
          simp only [coFr, coLeaf, coIdentAr, subArity_nil]; exact arityC_eq ws' h
      | cons s q => simp [Term.sub] at hp
  | .comp f g, E, ps, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv (by simpa [flatten] using h)
      obtain ⟨af, hf'⟩ := coFr_expand f hf
      obtain ⟨ag, hg'⟩ := coFr_expand g hg
      refine ⟨by simp only [coFr, coJoin, Expr.arity, af, ag], ?_⟩
      intro p t hp
      cases p with
      | nil =>
          simp only [Term.sub, Option.some.injEq] at hp; subst hp
          exact ⟨by simp [coOff, offAt_nil], by simp only [coFr, coJoin, subArity_nil, Expr.arity, af, ag]⟩
      | cons s q =>
          cases s with
          | compL =>
              obtain ⟨h1, h2⟩ := hf' q t hp
              exact ⟨by simp only [coOff, offAt, h1], by simp only [subArity, h2]⟩
          | compR =>
              obtain ⟨h1, h2⟩ := hg' q t hp
              exact ⟨by simp only [coOff, offAt, h1, af], by simp only [subArity, h2]⟩
          | tens_l => simp [Term.sub] at hp
          | tens_r => simp [Term.sub] at hp
  | .tensor f g, E, ps, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv (by simpa [flatten] using h)
      obtain ⟨af, hf'⟩ := coFr_expand f hf
      obtain ⟨ag, hg'⟩ := coFr_expand g hg
      refine ⟨by simp only [coFr, coJoin, Expr.arity, af, ag], ?_⟩
      intro p t hp
      cases p with
      | nil =>
          simp only [Term.sub, Option.some.injEq] at hp; subst hp
          exact ⟨by simp [coOff, offAt_nil], by simp only [coFr, coJoin, subArity_nil, Expr.arity, af, ag]⟩
      | cons s q =>
          cases s with
          | tens_l =>
              obtain ⟨h1, h2⟩ := hf' q t hp
              exact ⟨by simp only [coOff, offAt, h1], by simp only [subArity, h2]⟩
          | tens_r =>
              obtain ⟨h1, h2⟩ := hg' q t hp
              exact ⟨by simp only [coOff, offAt, h1, af], by simp only [subArity, h2]⟩
          | compL => simp [Term.sub] at hp
          | compR => simp [Term.sub] at hp

/-- **At the expansion of the flattened term, the table read at a position of a part is `offAt` and `subArity` of
the expansion**; it is empty at every other position. -/
theorem coLook_expand (t : Term Letter (Section14Composite.Piece P)) {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws' (flatten Cat ws t) = some (E, ps)) (p : List Step) :
    coLook p (coFr (coPieceAr X ws') (coIdentAr Cat ws X ws') t) =
      (t.sub p).map fun _ => (offAt E.2.2 p, subArity E.2.2 p) := by
  rw [coLook_tFr]
  rcases hp : t.sub p with _ | u
  · rfl
  · obtain ⟨h1, h2⟩ := (coFr_expand t h).2 p u hp
    simp only [Option.map_some, h1, h2]

/-- The table of the term of a disc, at the expansion of its flattened term, read at a position of a part. -/
theorem coLook_disc_expand (Δ : Disc Letter (Section14Composite.Piece P)) {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws' (flatten Cat ws (Δ.term (plusKinds Cat ws))) = some (E, ps)) (p : List Step) :
    coLook p (((coDOps (plusKinds Cat ws) (coPieceAr X ws') (coIdentAr Cat ws X ws') Δ).foldl coStep []).headD coNil) =
      ((Δ.term (plusKinds Cat ws)).sub p).map fun _ => (offAt E.2.2 p, subArity E.2.2 p) := by
  rw [coDOps_run, List.headD_cons]
  exact coLook_expand _ h p

end Expand

end SymPlGH.Paper.Section14Record
