module

public import SymPlGH.Paper.Section14PlusDiscFamilyDetMatch
public import SymPlGH.Paper.Section14PlusDiscFamilyCrossProg
public import SymPlGH.Paper.Section14PlusDiscFamilyReadRefs
public import SymPlGH.Paper.Section14PlusDiscTextGeometryTreeSplit

/-!
# The tokens of the disc of a detached tree, event by event (Lemma 14.36)

The events of a tree read backwards (`rEvs`) list its discs in the order of their tokens. Every event writes its own
tokens (`dtEmit`) from quantities read off the whole list: the positions of the gaps below it, a difference of two
running sums (`dtOffAt`); the counter of the local tensors, a sum over the events after it (`dtJAt`); and, at an event
opening a block, the length of the string of the items and of the front of the block, sums over the events up to the
one closing it (`dtItemsAt`, `dtFrontAt`). The back of a crossing writes its wraps, a readout its disc, the join of an
equality tensor the local tensor in its port, its duplication the end of the construction, and the first event of the
first subtree of an equality tensor the token of its disc. The tokens of the events, joined, are those of the disc of
the tree, its fronts add up to the front of the disc and its counter is the counter of the tree
(`detToks_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

/-! ## Running sums -/

section Sums

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The amount an event adds to the positions of the gaps after it. -/
def dtPosE : Ev → ℕ
  | .xpost p inv => (oflat Cat ws p (!inv)).length
  | .xpre p inv => 2 * evLen Cat ws (.xpre p inv)
  | .rd k p d => evLen Cat ws (.rd k p d)
  | _ => 0

/-- The amount an event takes from the positions of the gaps after it. -/
def dtNegE : Ev → ℕ
  | .xpre p inv => (oflat Cat ws p (!inv)).length
  | _ => 0

/-- The sums of a list of events. -/
def dtPosS (L : List Ev) : ℕ := (L.map (dtPosE Cat ws)).sum
def dtNegS (L : List Ev) : ℕ := (L.map (dtNegE Cat ws)).sum
def dtEvS (L : List Ev) : ℕ := (L.map (evLen Cat ws)).sum
def dtCostS (L : List Ev) : ℕ := (L.map evCost).sum

/-- **The shift of the gaps after a list of events.** -/
def dtOffS (L : List Ev) : ℕ := dtPosS Cat ws L - dtNegS Cat ws L

theorem dtPosS_append (L M : List Ev) : dtPosS Cat ws (L ++ M) = dtPosS Cat ws L + dtPosS Cat ws M := by
  simp [dtPosS]
theorem dtNegS_append (L M : List Ev) : dtNegS Cat ws (L ++ M) = dtNegS Cat ws L + dtNegS Cat ws M := by
  simp [dtNegS]
theorem dtEvS_append (L M : List Ev) : dtEvS Cat ws (L ++ M) = dtEvS Cat ws L + dtEvS Cat ws M := by
  simp [dtEvS]
theorem dtCostS_append (L M : List Ev) : dtCostS (L ++ M) = dtCostS L + dtCostS M := by
  simp [dtCostS]

mutual
theorem dtPosS_rEvs : ∀ t : RTree, dtPosS Cat ws (rEvs t) = dtNegS Cat ws (rEvs t) + dtEvS Cat ws (rEvs t)
  | .equality cs => by rw [rEvs]; exact dtPosS_rEvsF cs
  | .crossing _ p inv c => by
      have ih := dtPosS_rEvs c
      simp only [rEvs, dtPosS, dtNegS, dtEvS, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
        List.map_nil, List.sum_nil] at ih ⊢
      simp only [dtPosE, dtNegE, evLen] at ih ⊢
      omega
  | .readout _ k p d => by simp [rEvs, dtPosS, dtNegS, dtEvS, dtPosE, dtNegE]
  | .corner _ => by simp [rEvs, dtPosS, dtNegS, dtEvS, dtPosE, dtNegE, evLen]

theorem dtPosS_rEvsF : ∀ f : RForest, dtPosS Cat ws (rEvsF f) = dtNegS Cat ws (rEvsF f) + dtEvS Cat ws (rEvsF f)
  | .nil => by simp [rEvsF, dtPosS, dtNegS, dtEvS, dtPosE, dtNegE, evLen]
  | .cons t .nil => by rw [rEvsF]; exact dtPosS_rEvs t
  | .cons t (.cons u rest) => by
      have h1 := dtPosS_rEvsF (.cons u rest)
      have h2 := dtPosS_rEvs t
      simp only [rEvsF, dtPosS, dtNegS, dtEvS, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
        List.map_nil, List.sum_nil] at h1 h2 ⊢
      simp only [dtPosE, dtNegE, evLen] at h1 h2 ⊢
      omega
end

end Sums

/-! ## The events write their tokens -/

section Emit

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (i : ℕ) (s : Bool) (G0 : List ℕ) (j0 : ℕ)

/-- The shift of the gaps before the event at `k`. -/
def dtOffAt (L : List Ev) (k : ℕ) : ℕ := dtOffS Cat ws (L.take k)

/-- The gaps at the event at `k`. -/
def dtGAt (L : List Ev) (k : ℕ) : List ℕ := innerGaps (dtOffAt Cat ws L k) G0

/-- The counter of the local tensors at the event at `k`. -/
def dtJAt (L : List Ev) (k : ℕ) : ℕ := j0 + dtCostS (L.drop (k + 1))

/-- The events strictly inside the block opened at `s`. -/
def dtBlk (L : List Ev) (a : ℕ) : List Ev := (L.drop (a + 1)).take (dtCloseOf L a - (a + 1))

/-- The length of the string of the items of the block opened at `s`. -/
def dtItemsAt (L : List Ev) (a : ℕ) : ℕ := dtEvS Cat ws (dtBlk L a)

/-- The references of the wraps of the crossing whose back is at `s`. -/
def dtRefsAt (L : List Ev) (a p : ℕ) (inv : Bool) : List (ℕ × Bool) :=
  refsCut Cat ws (p + 1) p (!inv) (wrapCuts (oflat Cat ws p (!inv)).length (dtItemsAt Cat ws L a) (dtGAt Cat ws G0 L a))

/-- The disc of the readout at `k`. -/
def dtReadAt (L : List Ev) (k kk p d : ℕ) : Option (SDisc P) :=
  sDetRead Cat ws leg i s kk d p (dtJAt j0 L k) (dtGAt Cat ws G0 L k)

/-- The length of the front an event adds. -/
def dtFc (L : List Ev) (q : ℕ × Ev) : ℕ :=
  match q.2 with
  | .xpost p inv => 2 * sWLen Cat ws (crossFlat Cat ws (dtRefsAt Cat ws G0 L q.1 p inv))
  | .rd kk p d => ((dtReadAt Cat ws leg i s G0 j0 L q.1 kk p d).map (sFrontLen Cat ws)).getD 0
  | _ => 0

/-- The length of the front of the block opened at `s`. -/
def dtFrontAt (L : List Ev) (a : ℕ) : ℕ := ((dtIxs (dtBlk L a) (a + 1)).map (dtFc Cat ws leg i s G0 j0 L)).sum

/-- The local tensor in the port of an equality tensor of the tree. -/
def dtEqTerm (dup : CExpr P.R.signature) : STerm P :=
  .tensor (.ident (sLets Cat ws [Cat.colourLetter s true]))
    (.tensor (.atom (sDupCupPiece Cat ws s dup)) (.ident (sLets Cat ws [Cat.colourLetter s false])))

/-- The tokens of an equality tensor before the disc of its further subtrees. -/
def dtEqHead (dup : CExpr P.R.signature) (f : ℕ) : List (DTok P) :=
  (1, [sDetPort Cat ws s], none, sTermLocals (dtEqTerm Cat ws s dup), f) ::
    (Term.stoks (dtEqTerm Cat ws s dup) ++ [tokBodyDisc])

/-- The duplication of the equality tensor whose join is at `k`. -/
def dtDupAt (L : List Ev) (k : ℕ) : Option (CExpr P.R.signature) :=
  Cat.occAt ws leg i (dtJAt j0 L (dtCloseOf L k)) (Cat.eqDup s) [Cat.colourLetter s false]
    [Cat.colourLetter s false, Cat.colourLetter s false]

/-- The tokens an event writes, without the token of a disc of a first subtree. -/
def dtCoreE (L : List Ev) (q : ℕ × Ev) : Option (List (DTok P)) :=
  match q.2 with
  | .xpost p inv => some (crossPrefix Cat ws s (crossFlat Cat ws (dtRefsAt Cat ws G0 L q.1 p inv))
      (dtFrontAt Cat ws leg i s G0 j0 L q.1))
  | .xpre _ _ => some []
  | .swap => (dtDupAt Cat ws leg i s j0 L q.1).map fun dup => dtEqHead Cat ws s dup (dtFrontAt Cat ws leg i s G0 j0 L q.1)
  | .dup => some [tokBodyNil]
  | .rd kk p d => (dtReadAt Cat ws leg i s G0 j0 L q.1 kk p d).map (Disc.stoks Cat ws)
  | _ => none

/-- The event at `q.1` starts the first subtree of an equality tensor. -/
def dtBnd (L : List Ev) (q : ℕ × Ev) : Bool :=
  q.1 != 0 && !(L.getD (q.1 - 1) .empty).isOpen && !q.2.isClose

/-- **The tokens an event writes.** -/
def dtEmit (L : List Ev) (q : ℕ × Ev) : Option (List (DTok P)) :=
  (dtCoreE Cat ws leg i s G0 j0 L q).map fun l => if dtBnd L q then tokBodyDisc :: l else l

end Emit

/-- The join of optional lists, none when one of them is none. -/
def dtOptCat {α : Type} : List (Option (List α)) → Option (List α)
  | [] => some []
  | o :: os => o.bind fun l => (dtOptCat os).map (l ++ ·)

theorem dtOptCat_append {α : Type} : ∀ (a b : List (Option (List α))),
    dtOptCat (a ++ b) = (dtOptCat a).bind fun x => (dtOptCat b).map (x ++ ·)
  | [], b => by simp [dtOptCat]
  | o :: a, b => by
      rw [List.cons_append, dtOptCat, dtOptCat, dtOptCat_append a b]
      cases o with
      | none => rfl
      | some l =>
          simp only [Option.bind_some]
          cases dtOptCat a with
          | none => rfl
          | some x =>
              simp only [Option.bind_some, Option.map_some]
              cases dtOptCat b <;> simp

/-! ## A failing leaf fails the tree -/

section Corner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (i : ℕ) (s : Bool)

mutual
theorem sDetTree_corner : ∀ (t : RTree) (j : ℕ) (G : List ℕ), (rEvs t).any Ev.isCorner = true →
    sDetTree Cat ws leg i s t j G = none
  | .equality cs, j, G, h => by rw [rEvs] at h; rw [sDetTree]; exact sDetForest_corner cs j G h
  | .crossing _ p inv c, j, G, h => by
      have hc : (rEvs c).any Ev.isCorner = true := by
        simpa [rEvs, Ev.isCorner] using h
      rw [sDetTree, sDetTree_corner c _ _ hc]; rfl
  | .readout _ k p d, j, G, h => by simp [rEvs, Ev.isCorner] at h
  | .corner _, j, G, _ => rfl

theorem sDetForest_corner : ∀ (f : RForest) (j : ℕ) (G : List ℕ), (rEvsF f).any Ev.isCorner = true →
    sDetForest Cat ws leg i s f j G = none
  | .nil, _, _, _ => rfl
  | .cons t .nil, j, G, h => by rw [rEvsF] at h; rw [sDetForest]; exact sDetTree_corner t j G h
  | .cons t (.cons u rest), j, G, h => by
      rw [sDetForest]
      on_goal 2 => exact fun h => by cases h
      have hr : rEvsF (.cons t (.cons u rest)) = .swap :: (rEvsF (.cons u rest) ++ (rEvs t ++ [.dup])) := rfl
      rw [hr] at h
      simp only [List.any_cons, List.any_append, Ev.isCorner, Bool.false_or, Bool.or_false, List.any_nil] at h
      cases hd : Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false] with
      | none => rfl
      | some dup =>
          simp only [Option.bind_some]
          rcases Bool.or_eq_true_iff.mp h with h1 | h1
          · cases ht : sDetTree Cat ws leg i s t (j + 1)
                (innerGaps (dualItemsLen Cat ws (RForest.cons u rest).items) G) with
            | none => rfl
            | some tj => simp [sDetForest_corner (.cons u rest) tj.2 G h1]
          · rw [sDetTree_corner t _ _ h1]; rfl
end

theorem dtEvS_rEvs (t : RTree) (h : (rEvs t).any Ev.isCorner = false) :
    dtEvS Cat ws (rEvs t) = dualItemsLen Cat ws t.items := by
  rw [dualItemsLen_evs, rEvs_eq] at *
  have h' : (treeEvs t).any Ev.isCorner = false := by simpa using h
  rw [h']
  simp [dtEvS, List.map_reverse, List.sum_reverse]

theorem dtEvS_rEvsF (f : RForest) (h : (rEvsF f).any Ev.isCorner = false) :
    dtEvS Cat ws (rEvsF f) = dualItemsLen Cat ws f.items := by
  have e1 : rEvsF f = rEvs (.equality f) := rfl
  have e2 : f.items = (RTree.equality f).items := rfl
  rw [e1, e2]; rw [e1] at h; exact dtEvS_rEvs Cat ws _ h

end Corner

/-! ## The tokens of the events of a subtree -/

section Part

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (i : ℕ) (s : Bool) (G0 : List ℕ) (j0 : ℕ)

/-- The events before end with an event that does not open a block. -/
def lastClosed (A : List Ev) : Bool := (A.getLast?.map fun a => !a.isOpen).getD false

/-- The token of the disc of a first subtree, when the events before end with a closed block. -/
def dtPre (A : List Ev) : List (DTok P) := if lastClosed A then [tokBodyDisc] else []

theorem dtGetD_mid (A' M B : List Ev) (a : Ev) : (A' ++ [a] ++ M ++ B).getD A'.length Ev.empty = a := by
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp)]
  simp

theorem dtBnd_first (A M B : List Ev) (e : Ev) (l : List Ev) (_hM : M = e :: l) (he : e.isClose = false) :
    dtBnd (A ++ M ++ B) (A.length, e) = lastClosed A := by
  rcases List.eq_nil_or_concat A with rfl | ⟨A', a, rfl⟩
  · simp [dtBnd, lastClosed]
  · simp only [List.concat_eq_append]
    have h1 := dtGetD_mid A' M B a
    simp only [dtBnd, lastClosed, List.length_append, List.length_singleton, he, Bool.not_false, Bool.and_true,
      List.getLast?_append, List.getLast?_singleton, Nat.add_sub_cancel, h1]
    simp

theorem dtBnd_close (L : List Ev) (k : ℕ) (e : Ev) (he : e.isClose = true) : dtBnd L (k, e) = false := by
  simp [dtBnd, he]

theorem dtEmit_first (A M B : List Ev) (e : Ev) (l : List Ev) (hM : M = e :: l) (he : e.isClose = false) :
    dtEmit Cat ws leg i s G0 j0 (A ++ M ++ B) (A.length, e) =
      (dtCoreE Cat ws leg i s G0 j0 (A ++ M ++ B) (A.length, e)).map (dtPre A ++ ·) := by
  have hb := dtBnd_first A M B e l hM he
  cases h : lastClosed A <;>
    simp only [dtEmit, dtPre, hb, h, Bool.false_eq_true, ite_true, ite_false, List.singleton_append, List.nil_append]

theorem take_mid (A M B : List Ev) : (A ++ M ++ B).take A.length = A := by simp

theorem drop_mid (A M B : List Ev) : (A ++ M ++ B).drop (A.length + M.length) = B := by
  have : A.length + M.length = (A ++ M).length := by simp
  rw [this, List.drop_left]

theorem dtBlk_mid (A M B : List Ev) (o c : Ev) (N : List Ev) (hM : M = o :: (N ++ [c]))
    (hcl : dtCloseOf (A ++ M ++ B) A.length = A.length + M.length - 1) :
    dtBlk (A ++ M ++ B) A.length = N := by
  rw [dtBlk, hcl]
  subst hM
  have e1 : A ++ o :: (N ++ [c]) ++ B = (A ++ [o]) ++ (N ++ c :: B) := by simp
  have e2 : A.length + 1 = (A ++ [o]).length := by simp
  have e3 : A.length + (o :: (N ++ [c])).length - 1 - (A.length + 1) = N.length := by simp; omega
  rw [e3, e1, e2, List.drop_left, List.take_left']
  rfl

theorem dtOffS_snoc_open (A : List Ev) (p : ℕ) (inv : Bool) (hA : dtNegS Cat ws A ≤ dtPosS Cat ws A) :
    dtOffS Cat ws (A ++ [.xpost p inv]) = dtOffS Cat ws A + (oflat Cat ws p (!inv)).length ∧
      dtNegS Cat ws (A ++ [.xpost p inv]) ≤ dtPosS Cat ws (A ++ [.xpost p inv]) := by
  simp only [dtOffS, dtPosS_append, dtNegS_append]
  simp only [dtPosS, dtNegS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dtPosE, dtNegE] at hA ⊢
  constructor <;> omega

theorem dtOffS_snoc_swap (A : List Ev) (hA : dtNegS Cat ws A ≤ dtPosS Cat ws A) :
    dtOffS Cat ws (A ++ [.swap]) = dtOffS Cat ws A ∧ dtNegS Cat ws (A ++ [.swap]) ≤ dtPosS Cat ws (A ++ [.swap]) := by
  simp only [dtOffS, dtPosS_append, dtNegS_append]
  simp only [dtPosS, dtNegS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dtPosE, dtNegE] at hA ⊢
  constructor <;> omega

theorem dtOffS_append_forest (A : List Ev) (f : RForest) (hA : dtNegS Cat ws A ≤ dtPosS Cat ws A) :
    dtOffS Cat ws (A ++ rEvsF f) = dtOffS Cat ws A + dtEvS Cat ws (rEvsF f) ∧
      dtNegS Cat ws (A ++ rEvsF f) ≤ dtPosS Cat ws (A ++ rEvsF f) := by
  have := dtPosS_rEvsF Cat ws f
  simp only [dtOffS, dtPosS_append, dtNegS_append]
  constructor <;> omega

theorem sEqDisc_stoks (dup : CExpr P.R.signature) (Dr Dt : SDisc P) :
    Disc.stoks Cat ws (sEqDisc Cat ws s dup Dr Dt) =
      dtEqHead Cat ws s dup (sFrontLen Cat ws Dr + sFrontLen Cat ws Dt) ++ Disc.stoks Cat ws Dr ++
        (tokBodyDisc :: Disc.stoks Cat ws Dt) ++ [tokBodyNil] := by
  simp [sEqDisc, dtEqHead, dtEqTerm, Disc.stoks, Body.stoks, sBodyFrontLen, tokBodyDisc, tokBodyNil]

theorem sEqDisc_front (dup : CExpr P.R.signature) (Dr Dt : SDisc P) :
    sFrontLen Cat ws (sEqDisc Cat ws s dup Dr Dt) = sFrontLen Cat ws Dr + sFrontLen Cat ws Dt := by
  simp [sEqDisc, sFrontLen, sBodyFrontLen]

/-- The claim for the events of a subtree inside the list `L`. -/
def DtPart (L A B M : List Ev) (o : Option (SDisc P × ℕ)) : Prop :=
  dtOptCat ((dtIxs M A.length).map (dtEmit Cat ws leg i s G0 j0 L)) = o.map (fun D => dtPre A ++ Disc.stoks Cat ws D.1) ∧
    ∀ D, o = some D → ((dtIxs M A.length).map (dtFc Cat ws leg i s G0 j0 L)).sum = sFrontLen Cat ws D.1 ∧
      D.2 = j0 + dtCostS B + dtCostS M

theorem dtIxs_wrap (x y : Ev) (C : List Ev) (a : ℕ) :
    dtIxs (x :: (C ++ [y])) a = (a, x) :: (dtIxs C (a + 1) ++ [(a + 1 + C.length, y)]) := by
  rw [dtIxs, dtIxs_append]; rfl

theorem dtIxs_join (R T : List Ev) (a : ℕ) :
    dtIxs (.swap :: (R ++ (T ++ [.dup]))) a =
      (a, .swap) :: (dtIxs R (a + 1) ++ (dtIxs T (a + 1 + R.length) ++ [(a + 1 + R.length + T.length, .dup)])) := by
  rw [dtIxs, dtIxs_append, dtIxs_append]; rfl

theorem dtEmit_xpre (L : List Ev) (k p : ℕ) (inv : Bool) :
    dtEmit Cat ws leg i s G0 j0 L (k, .xpre p inv) = some [] := by
  simp [dtEmit, dtCoreE, dtBnd_close L k (.xpre p inv) rfl]

theorem dtEmit_dup (L : List Ev) (k : ℕ) :
    dtEmit Cat ws leg i s G0 j0 L (k, .dup) = some [tokBodyNil] := by
  simp [dtEmit, dtCoreE, dtBnd_close L k .dup rfl]

theorem lastClosed_open (A : List Ev) (e : Ev) (he : e.isOpen = true) : lastClosed (A ++ [e]) = false := by
  simp [lastClosed, he]

theorem lastClosed_forest (A : List Ev) (f : RForest) : lastClosed (A ++ rEvsF f) = true := by
  obtain ⟨l, e, he, ho⟩ := rEvsF_last f
  rw [he, ← List.append_assoc]
  simp [lastClosed, ho]

theorem dtJAt_last (A M B : List Ev) (hM : M ≠ []) :
    dtJAt j0 (A ++ M ++ B) (A.length + M.length - 1) = j0 + dtCostS B := by
  have : A.length + M.length - 1 + 1 = A.length + M.length := by
    have := List.length_pos_of_ne_nil hM; omega
  rw [dtJAt, this, drop_mid]

theorem dtOffAt_mid (A M B : List Ev) : dtOffAt Cat ws (A ++ M ++ B) A.length = dtOffS Cat ws A := by
  rw [dtOffAt, take_mid]

/-- The readout leaf. -/
theorem dtPart_readout (A B : List Ev) (key kk p d : ℕ) :
    DtPart Cat ws leg i s G0 j0 (A ++ rEvs (.readout key kk p d) ++ B) A B (rEvs (.readout key kk p d))
      (sDetTree Cat ws leg i s (.readout key kk p d) (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0)) := by
  have hL : A ++ rEvs (.readout key kk p d) ++ B = A ++ [.rd kk p d] ++ B := rfl
  have hj : dtJAt j0 (A ++ [.rd kk p d] ++ B) A.length = j0 + dtCostS B := by
    have := dtJAt_last j0 A [.rd kk p d] B (by simp)
    rwa [List.length_singleton, Nat.add_sub_cancel] at this
  have hg : dtGAt Cat ws G0 (A ++ [.rd kk p d] ++ B) A.length = innerGaps (dtOffS Cat ws A) G0 := by
    rw [dtGAt, dtOffAt_mid]
  have he := dtEmit_first Cat ws leg i s G0 j0 A [.rd kk p d] B (.rd kk p d) [] rfl rfl
  have hr : sDetTree Cat ws leg i s (.readout key kk p d) (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0) =
      (sDetRead Cat ws leg i s kk d p (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0)).map
        fun D => (D, j0 + dtCostS B + d + 1) := rfl
  have hc : dtCoreE Cat ws leg i s G0 j0 (A ++ [.rd kk p d] ++ B) (A.length, .rd kk p d) =
      (sDetRead Cat ws leg i s kk d p (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0)).map (Disc.stoks Cat ws) := by
    simp only [dtCoreE, dtReadAt, hj, hg]
  have hf : dtFc Cat ws leg i s G0 j0 (A ++ [.rd kk p d] ++ B) (A.length, .rd kk p d) =
      ((sDetRead Cat ws leg i s kk d p (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0)).map
        (sFrontLen Cat ws)).getD 0 := by
    simp only [dtFc, dtReadAt, hj, hg]
  have hix : dtIxs (rEvs (.readout key kk p d)) A.length = [(A.length, .rd kk p d)] := rfl
  rw [hL, hr]
  unfold DtPart
  rw [hix]
  refine ⟨?_, ?_⟩
  · rw [List.map_cons, List.map_nil, dtOptCat, dtOptCat, he, hc]
    cases sDetRead Cat ws leg i s kk d p (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0) <;> simp
  · intro D hD
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hf]
    cases h : sDetRead Cat ws leg i s kk d p (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0) with
    | none => rw [h] at hD; simp at hD
    | some D' =>
        rw [h] at hD; simp only [Option.map_some, Option.some.injEq] at hD; subst hD
        simp [dtCostS, evCost, rEvs]; omega

/-- A corner leaf. -/
theorem dtPart_corner (A B : List Ev) (c : ℕ) (j : ℕ) (G : List ℕ) :
    DtPart Cat ws leg i s G0 j0 (A ++ rEvs (.corner c) ++ B) A B (rEvs (.corner c))
      (sDetTree Cat ws leg i s (.corner c) j G) := by
  have he := dtEmit_first Cat ws leg i s G0 j0 A (rEvs (.corner c)) B .corner [] rfl rfl
  refine ⟨?_, fun D hD => by simp [sDetTree] at hD⟩
  simp only [rEvs, dtIxs, List.map_cons, List.map_nil, dtOptCat] at he ⊢
  rw [he]; simp [dtCoreE, sDetTree]

/-- An equality tensor without further legs. -/
theorem dtPart_nil (A B : List Ev) (j : ℕ) (G : List ℕ) :
    DtPart Cat ws leg i s G0 j0 (A ++ rEvsF .nil ++ B) A B (rEvsF .nil) (sDetForest Cat ws leg i s .nil j G) := by
  have he := dtEmit_first Cat ws leg i s G0 j0 A (rEvsF .nil) B .empty [] rfl rfl
  refine ⟨?_, fun D hD => by simp [sDetForest] at hD⟩
  simp only [rEvsF, dtIxs, List.map_cons, List.map_nil, dtOptCat] at he ⊢
  rw [he]; simp [dtCoreE, sDetForest]

/-- A crossing. -/
theorem dtPart_crossing (A B : List Ev) (key p : ℕ) (inv : Bool) (c : RTree)
    (ih : DtPart Cat ws leg i s G0 j0 (A ++ rEvs (.crossing key p inv c) ++ B) (A ++ [.xpost p inv]) (.xpre p inv :: B)
      (rEvs c) (sDetTree Cat ws leg i s c (j0 + dtCostS B)
        (innerGaps (oflat Cat ws p (!inv)).length (innerGaps (dtOffS Cat ws A) G0)))) :
    DtPart Cat ws leg i s G0 j0 (A ++ rEvs (.crossing key p inv c) ++ B) A B (rEvs (.crossing key p inv c))
      (sDetTree Cat ws leg i s (.crossing key p inv c) (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0)) := by
  set L := A ++ rEvs (.crossing key p inv c) ++ B with hL
  set G := innerGaps (dtOffS Cat ws A) G0
  set j := j0 + dtCostS B
  have hM : rEvs (.crossing key p inv c) = .xpost p inv :: (rEvs c ++ [.xpre p inv]) := rfl
  have hcl : dtCloseOf L A.length = A.length + (rEvs (.crossing key p inv c)).length - 1 :=
    dtCloseOf_block A _ B (rEvs_balanced _) _ _ hM rfl
  have hblk : dtBlk L A.length = rEvs c := dtBlk_mid A _ B _ _ _ hM hcl
  have hg : dtGAt Cat ws G0 L A.length = G := by rw [dtGAt, hL, dtOffAt_mid]
  have he := dtEmit_first Cat ws leg i s G0 j0 A (rEvs (.crossing key p inv c)) B (.xpost p inv) _ hM rfl
  have hpre : dtPre (P := P) (A ++ [.xpost p inv]) = [] := by simp [dtPre, lastClosed_open _ (.xpost p inv) rfl]
  have hlenA : (A ++ [Ev.xpost p inv]).length = A.length + 1 := by simp
  obtain ⟨ihT, ihF⟩ := ih
  rw [hlenA] at ihT ihF
  have hcost : dtCostS (.xpre p inv :: B) = dtCostS B := by simp [dtCostS, evCost]
  simp only [hcost, hpre, List.nil_append] at ihT ihF
  have hsplit : dtIxs (rEvs (.crossing key p inv c)) A.length =
      (A.length, .xpost p inv) :: (dtIxs (rEvs c) (A.length + 1) ++ [(A.length + 1 + (rEvs c).length, .xpre p inv)]) := by
    rw [hM, dtIxs_wrap]
  rw [← hL] at he
  have hrec : sDetTree Cat ws leg i s (.crossing key p inv c) j G =
      (sDetTree Cat ws leg i s c j (innerGaps (oflat Cat ws p (!inv)).length G)).map fun dc =>
        (sCrossWraps Cat ws s (refsCut Cat ws (p + 1) p (!inv) (wrapCuts (oflat Cat ws p (!inv)).length
          (dualItemsLen Cat ws c.items) G)) dc.1, dc.2) := rfl
  rw [hrec]
  cases hc : sDetTree Cat ws leg i s c j (innerGaps (oflat Cat ws p (!inv)).length G) with
  | none =>
      rw [hc] at ihT
      refine ⟨?_, fun D hD => by simp at hD⟩
      rw [hsplit, List.map_cons, dtOptCat, he, List.map_append, dtOptCat_append, ihT]
      simp [dtCoreE]
  | some dc =>
      rw [hc] at ihT ihF
      obtain ⟨hfront, hcount⟩ := ihF dc rfl
      have hnc : (rEvs c).any Ev.isCorner = false := by
        cases h : (rEvs c).any Ev.isCorner
        · rfl
        · rw [sDetTree_corner Cat ws leg i s c _ _ h] at hc; simp at hc
      have hitems : dtItemsAt Cat ws L A.length = dualItemsLen Cat ws c.items := by
        rw [dtItemsAt, hblk, dtEvS_rEvs Cat ws c hnc]
      have hrefs : dtRefsAt Cat ws G0 L A.length p inv = refsCut Cat ws (p + 1) p (!inv)
          (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G) := by
        rw [dtRefsAt, hitems, hg]
      have hfa : dtFrontAt Cat ws leg i s G0 j0 L A.length = sFrontLen Cat ws dc.1 := by
        rw [dtFrontAt, hblk, hfront]
      have hw := tdOf_crossWraps (Cat := Cat) ws s dc.1 (refsCut Cat ws (p + 1) p (!inv)
        (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G))
      simp only [tdOf, Prod.mk.injEq] at hw
      refine ⟨?_, ?_⟩
      · rw [hsplit, List.map_cons, dtOptCat, he, List.map_append, dtOptCat_append, ihT]
        simp only [dtCoreE, hrefs, hfa, List.map_cons, List.map_nil, dtEmit_xpre, dtOptCat, Option.map_some,
          Option.bind_some, List.append_nil, hw.1, List.append_assoc]
      · intro D hD
        simp only [Option.map_some, Option.some.injEq] at hD
        subst hD
        refine ⟨?_, ?_⟩
        · rw [hsplit, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hfront]
          simp only [dtFc, hrefs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw.2]
          omega
        · simp only [hcount, hM, dtCostS, List.map_cons, List.map_append, List.sum_cons, List.sum_append, evCost,
            List.map_nil, List.sum_nil]
          omega

theorem sDetForest_cons2 (t u : RTree) (rest : RForest) (j : ℕ) (G : List ℕ) :
    sDetForest Cat ws leg i s (.cons t (.cons u rest)) j G =
      (Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false]).bind fun dup =>
        (sDetTree Cat ws leg i s t (j + 1) (innerGaps (dualItemsLen Cat ws (RForest.cons u rest).items) G)).bind
          fun tj => (sDetForest Cat ws leg i s (.cons u rest) tj.2 G).map fun rj =>
            (sEqDisc Cat ws s dup rj.1 tj.1, rj.2) := by
  rw [sDetForest]; intro h; cases h

/-- An equality tensor of at least two further legs. -/
theorem dtPart_join (A B : List Ev) (t u : RTree) (rest : RForest)
    (ihR : DtPart Cat ws leg i s G0 j0 (A ++ rEvsF (.cons t (.cons u rest)) ++ B) (A ++ [.swap])
      (rEvs t ++ .dup :: B) (rEvsF (.cons u rest))
      (sDetForest Cat ws leg i s (.cons u rest) (j0 + dtCostS (rEvs t ++ .dup :: B)) (innerGaps (dtOffS Cat ws A) G0)))
    (ihT : DtPart Cat ws leg i s G0 j0 (A ++ rEvsF (.cons t (.cons u rest)) ++ B) ((A ++ [.swap]) ++ rEvsF (.cons u rest))
      (.dup :: B) (rEvs t)
      (sDetTree Cat ws leg i s t (j0 + dtCostS (.dup :: B))
        (innerGaps (dtEvS Cat ws (rEvsF (.cons u rest))) (innerGaps (dtOffS Cat ws A) G0)))) :
    DtPart Cat ws leg i s G0 j0 (A ++ rEvsF (.cons t (.cons u rest)) ++ B) A B (rEvsF (.cons t (.cons u rest)))
      (sDetForest Cat ws leg i s (.cons t (.cons u rest)) (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0)) := by
  set R : RForest := .cons u rest
  set L := A ++ rEvsF (.cons t R) ++ B with hL
  set G := innerGaps (dtOffS Cat ws A) G0
  set j := j0 + dtCostS B
  have hM : rEvsF (.cons t R) = .swap :: (rEvsF R ++ (rEvs t ++ [.dup])) := rfl
  have hM' : rEvsF (.cons t R) = .swap :: ((rEvsF R ++ rEvs t) ++ [.dup]) := by rw [hM, List.append_assoc]
  have hcl : dtCloseOf L A.length = A.length + (rEvsF (.cons t R)).length - 1 :=
    dtCloseOf_block A _ B (rEvsF_balanced _) _ _ hM rfl
  have hblk : dtBlk L A.length = rEvsF R ++ rEvs t := dtBlk_mid A _ B _ _ _ hM' hcl
  have hjd : dtJAt j0 L (dtCloseOf L A.length) = j := by
    rw [hcl, hL]; exact dtJAt_last j0 A _ B (by rw [hM]; simp)
  have he := dtEmit_first Cat ws leg i s G0 j0 A (rEvsF (.cons t R)) B .swap _ hM rfl
  rw [← hL] at he
  have hpreR : dtPre (P := P) (A ++ [.swap]) = [] := by
    unfold dtPre; rw [lastClosed_open A .swap rfl]; rfl
  have hpreT : dtPre (P := P) ((A ++ [.swap]) ++ rEvsF R) = [tokBodyDisc] := by
    unfold dtPre; rw [lastClosed_forest]; rfl
  have hlR : (A ++ [Ev.swap]).length = A.length + 1 := by simp
  have hlT : ((A ++ [Ev.swap]) ++ rEvsF R).length = A.length + 1 + (rEvsF R).length := by simp; omega
  obtain ⟨ihRT, ihRF⟩ := ihR
  obtain ⟨ihTT, ihTF⟩ := ihT
  rw [hlR, hpreR] at ihRT
  rw [hlR] at ihRF
  rw [hlT, hpreT] at ihTT
  rw [hlT] at ihTF
  simp only [List.nil_append] at ihRT
  have hsplit : dtIxs (rEvsF (.cons t R)) A.length = (A.length, .swap) :: (dtIxs (rEvsF R) (A.length + 1) ++
      (dtIxs (rEvs t) (A.length + 1 + (rEvsF R).length) ++
        [(A.length + 1 + (rEvsF R).length + (rEvs t).length, .dup)])) := by
    rw [hM, dtIxs_join]
  have hcore : dtCoreE Cat ws leg i s G0 j0 L (A.length, .swap) =
      (Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
        [Cat.colourLetter s false, Cat.colourLetter s false]).map
        fun dup => dtEqHead Cat ws s dup (dtFrontAt Cat ws leg i s G0 j0 L A.length) := by
    simp only [dtCoreE, dtDupAt, hjd]
  have hfa : dtFrontAt Cat ws leg i s G0 j0 L A.length =
      ((dtIxs (rEvsF R) (A.length + 1)).map (dtFc Cat ws leg i s G0 j0 L)).sum +
        ((dtIxs (rEvs t) (A.length + 1 + (rEvsF R).length)).map (dtFc Cat ws leg i s G0 j0 L)).sum := by
    rw [dtFrontAt, hblk, dtIxs_append, List.map_append, List.sum_append]
  rw [sDetForest_cons2]
  unfold DtPart
  have hLHS : dtOptCat ((dtIxs (rEvsF (.cons t R)) A.length).map (dtEmit Cat ws leg i s G0 j0 L)) =
      (dtEmit Cat ws leg i s G0 j0 L (A.length, .swap)).bind fun l =>
        ((dtOptCat ((dtIxs (rEvsF R) (A.length + 1)).map (dtEmit Cat ws leg i s G0 j0 L))).bind fun x =>
          (dtOptCat ((dtIxs (rEvs t) (A.length + 1 + (rEvsF R).length)).map (dtEmit Cat ws leg i s G0 j0 L))).map
            fun y => x ++ (y ++ [tokBodyNil])).map (l ++ ·) := by
    rw [hsplit, List.map_cons, dtOptCat, List.map_append, dtOptCat_append, List.map_append, dtOptCat_append]
    simp only [List.map_cons, List.map_nil, dtEmit_dup, dtOptCat, Option.map_some, Option.bind_some,
      List.append_nil]
    cases dtEmit Cat ws leg i s G0 j0 L (A.length, .swap) <;>
    cases dtOptCat ((dtIxs (rEvsF R) (A.length + 1)).map (dtEmit Cat ws leg i s G0 j0 L)) <;>
    cases dtOptCat ((dtIxs (rEvs t) (A.length + 1 + (rEvsF R).length)).map (dtEmit Cat ws leg i s G0 j0 L)) <;> simp
  by_cases hcor : (rEvsF R).any Ev.isCorner = true
  · have hRn : ∀ j' G', sDetForest Cat ws leg i s (.cons u rest) j' G' = none := fun j' G' =>
      sDetForest_corner Cat ws leg i s R j' G' hcor
    rw [hRn] at ihRT
    refine ⟨?_, ?_⟩
    · rw [hLHS, ihRT]
      simp only [Option.map_none, Option.bind_none]
      have h1 : ∀ o : Option (List (DTok P)), (o.bind fun _ => (none : Option (List (DTok P)))) = none :=
        fun o => by cases o <;> rfl
      rw [h1]
      cases Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false] with
      | none => rfl
      | some dup =>
          simp only [Option.bind_some]
          cases sDetTree Cat ws leg i s t (j + 1) (innerGaps (dualItemsLen Cat ws R.items) G) <;> simp [hRn]
    · intro D hD
      cases h1 : Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false] with
      | none => rw [h1] at hD; simp at hD
      | some dup =>
          rw [h1] at hD
          cases h2 : sDetTree Cat ws leg i s t (j + 1) (innerGaps (dualItemsLen Cat ws R.items) G) with
          | none => rw [h2] at hD; simp at hD
          | some tj => rw [h2] at hD; simp [hRn] at hD
  · have hnc : (rEvsF R).any Ev.isCorner = false := by simpa using hcor
    have hGt : innerGaps (dtEvS Cat ws (rEvsF R)) G = innerGaps (dualItemsLen Cat ws R.items) G := by
      rw [dtEvS_rEvsF Cat ws R hnc]
    have hjt : j0 + dtCostS (.dup :: B) = j + 1 := by simp [j, dtCostS, evCost]; omega
    rw [hGt, hjt] at ihTT ihTF
    rw [he] at hLHS
    rw [hLHS]
    cases hd : Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
        [Cat.colourLetter s false, Cat.colourLetter s false] with
    | none =>
        refine ⟨?_, fun D hD => by simp at hD⟩
        simp [hcore, hd]
    | some dup =>
        simp only [Option.bind_some]
        cases ht : sDetTree Cat ws leg i s t (j + 1) (innerGaps (dualItemsLen Cat ws R.items) G) with
        | none =>
            rw [ht] at ihTT
            refine ⟨?_, fun D hD => by simp at hD⟩
            rw [ihTT]
            simp only [hcore, hd, Option.map_some, Option.bind_some, Option.map_none, Option.bind_none]
            cases dtOptCat ((dtIxs (rEvsF R) (A.length + 1)).map (dtEmit Cat ws leg i s G0 j0 L)) <;> simp
        | some tj =>
            rw [ht] at ihTT ihTF
            obtain ⟨hfT, hcT⟩ := ihTF tj rfl
            have hjR : j0 + dtCostS (rEvs t ++ .dup :: B) = tj.2 := by
              rw [hcT]; simp only [j, dtCostS, List.map_append, List.sum_append, List.map_cons, List.sum_cons, evCost]
              omega
            rw [hjR] at ihRT ihRF
            simp only [Option.bind_some]
            cases hr : sDetForest Cat ws leg i s R tj.2 G with
            | none =>
                rw [hr] at ihRT
                refine ⟨?_, fun D hD => by simp at hD⟩
                simp [hcore, hd, ihRT]
            | some rj =>
                rw [hr] at ihRT ihRF
                obtain ⟨hfR, hcR⟩ := ihRF rj rfl
                refine ⟨?_, ?_⟩
                · simp only [hcore, hd, ihRT, ihTT, Option.map_some, Option.bind_some, hfa, hfR, hfT,
                    sEqDisc_stoks, List.append_assoc, List.cons_append, List.nil_append]
                · intro D hD
                  simp only [Option.map_some, Option.some.injEq] at hD
                  subst hD
                  refine ⟨?_, ?_⟩
                  · rw [hsplit, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_append,
                      List.sum_append, hfR, hfT, sEqDisc_front]
                    simp [dtFc]
                  · rw [hcR, hcT]
                    simp only [j, hM, dtCostS, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
                      evCost, List.map_nil, List.sum_nil]
                    omega

end Part

section Main

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (i : ℕ) (s : Bool) (G0 : List ℕ) (j0 : ℕ)

mutual
theorem dtPart_tree : ∀ (t : RTree) (A B : List Ev), dtNegS Cat ws A ≤ dtPosS Cat ws A →
    DtPart Cat ws leg i s G0 j0 (A ++ rEvs t ++ B) A B (rEvs t)
      (sDetTree Cat ws leg i s t (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0))
  | .equality cs, A, B, hA => dtPart_forest cs A B hA
  | .crossing key p inv c, A, B, hA => by
      obtain ⟨hoff, hA'⟩ := dtOffS_snoc_open Cat ws A p inv hA
      have ih := dtPart_tree c (A ++ [.xpost p inv]) (.xpre p inv :: B) hA'
      have hL : A ++ [.xpost p inv] ++ rEvs c ++ (.xpre p inv :: B) = A ++ rEvs (.crossing key p inv c) ++ B := by
        simp [rEvs]
      have hc : dtCostS (.xpre p inv :: B) = dtCostS B := by simp [dtCostS, evCost]
      rw [hL, hc, hoff, innerGaps_add] at ih
      exact dtPart_crossing Cat ws leg i s G0 j0 A B key p inv c ih
  | .readout key kk p d, A, B, _ => dtPart_readout Cat ws leg i s G0 j0 A B key kk p d
  | .corner c, A, B, _ => dtPart_corner Cat ws leg i s G0 j0 A B c _ _

theorem dtPart_forest : ∀ (f : RForest) (A B : List Ev), dtNegS Cat ws A ≤ dtPosS Cat ws A →
    DtPart Cat ws leg i s G0 j0 (A ++ rEvsF f ++ B) A B (rEvsF f)
      (sDetForest Cat ws leg i s f (j0 + dtCostS B) (innerGaps (dtOffS Cat ws A) G0))
  | .nil, A, B, _ => dtPart_nil Cat ws leg i s G0 j0 A B _ _
  | .cons t .nil, A, B, hA => dtPart_tree t A B hA
  | .cons t (.cons u rest), A, B, hA => by
      obtain ⟨hoffR, hAR⟩ := dtOffS_snoc_swap Cat ws A hA
      have ihR := dtPart_forest (.cons u rest) (A ++ [.swap]) (rEvs t ++ .dup :: B) hAR
      obtain ⟨hoffT, hAT⟩ := dtOffS_append_forest Cat ws (A ++ [.swap]) (.cons u rest) hAR
      have ihT := dtPart_tree t ((A ++ [.swap]) ++ rEvsF (.cons u rest)) (.dup :: B) hAT
      have hM : rEvsF (.cons t (.cons u rest)) = .swap :: (rEvsF (.cons u rest) ++ (rEvs t ++ [.dup])) := rfl
      have hLR : A ++ [.swap] ++ rEvsF (.cons u rest) ++ (rEvs t ++ .dup :: B) =
          A ++ rEvsF (.cons t (.cons u rest)) ++ B := by rw [hM]; simp
      have hLT : (A ++ [.swap]) ++ rEvsF (.cons u rest) ++ rEvs t ++ (.dup :: B) =
          A ++ rEvsF (.cons t (.cons u rest)) ++ B := by rw [hM]; simp
      rw [hLR, hoffR] at ihR
      rw [hLT, hoffT, hoffR, innerGaps_add] at ihT
      exact dtPart_join Cat ws leg i s G0 j0 A B t u rest ihR ihT
end

/-- **The tokens of the events of a tree are those of its disc**, with the front and the counter. -/
theorem detToks_eq (t : RTree) :
    (dtOptCat ((dtIxs (rEvs t) 0).map (dtEmit Cat ws leg i s G0 j0 (rEvs t)))).map
        (fun toks => ((toks, ((dtIxs (rEvs t) 0).map (dtFc Cat ws leg i s G0 j0 (rEvs t))).sum),
          j0 + dtCostS (rEvs t))) =
      (sDetTree Cat ws leg i s t j0 G0).map fun v => (tdOf Cat ws v.1, v.2) := by
  have h := dtPart_tree Cat ws leg i s G0 j0 t [] [] (by simp [dtNegS, dtPosS])
  have e1 : ([] : List Ev) ++ rEvs t ++ [] = rEvs t := by simp
  have e2 : dtCostS [] = 0 := rfl
  have e3 : dtOffS Cat ws [] = 0 := rfl
  have e4 : dtPre (P := P) [] = [] := rfl
  rw [e1, e2, e3, innerGaps_zero, Nat.add_zero] at h
  obtain ⟨hT, hF⟩ := h
  simp only [List.length_nil, e4, List.nil_append] at hT hF
  rw [hT]
  cases hd : sDetTree Cat ws leg i s t j0 G0 with
  | none => rfl
  | some D =>
      obtain ⟨hf, hc⟩ := hF D hd
      simp only [Option.map_some, tdOf, hf, hc, e2, Nat.add_zero]

end Main

end SymPlGH.Paper.Section14Record
