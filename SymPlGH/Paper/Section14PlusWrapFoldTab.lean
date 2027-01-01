module

public import SymPlGH.Paper.Section14PlusWrapFold

/-!
# Lemma 14.36, Rule 2 on a compressed word

The inside permutation goes right to left, while the state of the letter fold
goes left to right. A table at a node takes the permutation at its inside
boundary to the permutation at its outside boundary and the transformation of
the fold state. Composition uses two table lookups even for a repeated child.
The explicit list of annotated letters is used only to specify the result.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (finTypeBits)

abbrev WrapEffect (H U : Type) := H → H × (U → U)

namespace WrapEffect

variable {A B H U : Type} (outer : B → H → H) (readB : B → H → A) (upd : U → A → U)

/-- The value on the empty string. -/
def empty : WrapEffect H U := fun h => (h, id)

/-- The value of one letter, read at the permutation of its interior. -/
def atom (b : B) : WrapEffect H U := fun h => (outer b h, fun u => upd u (readB b h))

/-- Composition for concatenation in outside-in order. -/
def cat (f g : WrapEffect H U) : WrapEffect H U := fun h =>
  let r := g h
  let l := f r.1
  (l.1, r.2 ∘ l.2)

/-- The permutation obtained by enclosing the inside word by the indicated letters. -/
def liftB (bs : List B) (h : H) : H := bs.foldr outer h

/-- The semantic list of annotated letters. -/
def labels : List B → H → List A
  | [], _ => []
  | b :: bs, h => readB b (liftB outer bs h) :: labels bs h

/-- The specification of a table by the semantic list. -/
def ofList (bs : List B) : WrapEffect H U := fun h =>
  (liftB outer bs h, fun u => (labels outer readB bs h).foldl upd u)

theorem ofList_nil : ofList outer readB upd [] = empty := rfl

theorem ofList_singleton (b : B) : ofList outer readB upd [b] = atom outer readB upd b := rfl

theorem liftB_append (bs cs : List B) (h : H) :
    liftB outer (bs ++ cs) h = liftB outer bs (liftB outer cs h) :=
  List.foldr_append

theorem labels_append (bs cs : List B) (h : H) :
    labels outer readB (bs ++ cs) h =
      labels outer readB bs (liftB outer cs h) ++ labels outer readB cs h := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, labels, liftB_append, ih]

theorem ofList_append (bs cs : List B) :
    ofList outer readB upd (bs ++ cs) = cat (ofList outer readB upd bs) (ofList outer readB upd cs) := by
  funext h
  simp only [ofList, cat, liftB_append, labels_append, List.foldl_append, Function.comp_def]

/-- Both orientations of the word. -/
def both (dual : B → B) (bs : List B) : WrapEffect H U × WrapEffect H U :=
  (ofList outer readB upd bs, ofList outer readB upd (bs.reverse.map dual))

def pairCat (f g : WrapEffect H U × WrapEffect H U) : WrapEffect H U × WrapEffect H U :=
  (cat f.1 g.1, cat g.2 f.2)

theorem both_append (dual : B → B) (bs cs : List B) :
    both outer readB upd dual (bs ++ cs) =
      pairCat (both outer readB upd dual bs) (both outer readB upd dual cs) := by
  simp only [both, pairCat, List.reverse_append, List.map_append, ofList_append]

theorem both_dual {dual : B → B} (hd : Function.Involutive dual) (bs : List B) :
    both outer readB upd dual (bs.reverse.map dual) = (both outer readB upd dual bs).swap := by
  simp only [both, ← List.map_reverse, List.reverse_reverse, List.map_map, hd.comp_self, List.map_id_fun]
  rfl

end WrapEffect

section Choose

variable {Q S H Cls : Type} [Fintype H] [DecidableEq H] [Fintype S] [DecidableEq S] [Fintype Cls] {eQ : BitEncoding Q}
  {r' nD : ℕ} (tabP : Program Q (WrapEffect H (S × (Fin nD → Fin nD))) eQ (finTypeBits _))
  (insideP : Program Q H eQ (finTypeBits H)) (initP : Program Q S eQ (finTypeBits S))
  (hrC : Fintype.card Cls * nD ^ nD ≤ r') (clOf : S → Cls)

/-- The choice program takes the table of the node and two boundary values. -/
def plusWrapTableChooseP : Program Q (Fin r') eQ (finBitEncoding r') :=
  (ofFiniteDomain _ (finBitEncoding r') (fun z =>
    let r := (z.1 z.2.1).2 (z.2.2, id)
    plusWrapChoiceOf hrC (clOf r.1) r.2)).comp (tabP.fanout (insideP.fanout initP))

variable {A B : Type} (outer : B → H → H) (readB : B → H → A) (next : A → S → S)
  (step : A → S → Fin nD → Fin nD)

theorem plusWrapTableChooseP_run (q : Q) (bs : List B)
    (ht : tabP.run q = WrapEffect.ofList outer readB (plusWrapFoldUpd next step) bs) :
    (plusWrapTableChooseP tabP insideP initP hrC clOf).run q =
      plusWrapChoiceOf hrC
        (clOf (threadNext next (WrapEffect.labels outer readB bs (insideP.run q)) (initP.run q)))
        (threadRun next step (WrapEffect.labels outer readB bs (insideP.run q)) (initP.run q)) := by
  simp only [plusWrapTableChooseP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, ht,
    WrapEffect.ofList, plusWrapFold_foldl]
  rfl

/-- Comparison to the ordinary program at a point. Its letter input may be
a constant carrying the semantic list for this particular point. -/
theorem plusWrapTableChooseP_eq_fold [Fintype A] (q : Q) (bs : List B)
    (ht : tabP.run q = WrapEffect.ofList outer readB (plusWrapFoldUpd next step) bs)
    (sR : S) :
    (plusWrapTableChooseP tabP insideP initP hrC clOf).run q =
      (plusWrapFoldChooseP next step
        (constant _ _ (WrapEffect.labels outer readB bs (insideP.run q))) initP sR hrC clOf).run q := by
  rw [plusWrapTableChooseP_run tabP insideP initP hrC clOf outer readB next step q bs ht,
    plusWrapFoldChooseP_run, constant_run]

end Choose


end SymPlGH.Paper.Section14Record
