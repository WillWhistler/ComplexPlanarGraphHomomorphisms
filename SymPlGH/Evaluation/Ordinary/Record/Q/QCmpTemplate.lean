module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QStepTemplates

/-!
# The template of the comparison as the template of an expression

See Lemmas 17.27 and 17.26.

The printed template of the comparison of a group is the Q template of the **labelled four-copy expression**
(`qCmpExpr`) whose atoms are their codes: the first copy of the decorated prefix state; the second copy, its atoms
with the label references of the first `L` and of its own bent `L`, rotated by the letters of `L` with the cups of
the letters carrying the label references of the wires to their left and of their legs; the reflection of the second
copy rotated by the letters of `L U`; the reflection of the first copy (`qCmpTOf_eq`). The expression is built with:

* atoms changed along a map that keeps their words (`PExpr.mapAtomsG`);
* the reflection with every atom exchanged along a map that exchanges the words (`PExpr.flipG`), which reverses the
  layers and keeps the slots (`slotAtoms_flipG`);
* the rotation by a list of letters with cups and caps depending on the letters after them (`rotWordG`), which puts
  the nested cups first and the caps last (`slotAtoms_rotWordG`).

The label references of the positions of the word of a prefix that runs are as many as its letters
(`length_layersStateSL_labs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

/-! ## Maps, reflections and rotations of expressions -/

section Generic

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (s : Fin n → ℕ)

/-- **An expression with its atoms changed along a map that keeps their words.** -/
def PExpr.mapAtomsG {B : Type} {inp' out' : B → List (Fin n)} (f : A → B) (hi : ∀ a, inp' (f a) = inp a)
    (ho : ∀ a, out' (f a) = out a) : ∀ {u v : List (Fin n)}, PExpr A inp out u v → PExpr B inp' out' u v
  | _, _, .atom a => castP (hi a) (ho a) (.atom (f a))
  | _, _, .id w => .id w
  | _, _, .comp e₁ e₂ => .comp (PExpr.mapAtomsG f hi ho e₁) (PExpr.mapAtomsG f hi ho e₂)
  | _, _, .tensor e₁ e₂ => .tensor (PExpr.mapAtomsG f hi ho e₁) (PExpr.mapAtomsG f hi ho e₂)

/-- Mapping the atoms of an expression maps its slot atoms. -/
theorem slotAtoms_mapAtomsG {B : Type} {inp' out' : B → List (Fin n)} (f : A → B) (hi : ∀ a, inp' (f a) = inp a)
    (ho : ∀ a, out' (f a) = out a) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    PExpr.slotAtoms s (PExpr.mapAtomsG f hi ho e) = (PExpr.slotAtoms s e).map fun l => (l.1, f l.2)
  | _, _, .atom a => by simp only [PExpr.mapAtomsG, slotAtoms_castP]; rfl
  | _, _, .id _ => rfl
  | _, _, .comp e₁ e₂ => by
    simp only [PExpr.mapAtomsG, slotAtoms_comp, slotAtoms_mapAtomsG f hi ho e₁, slotAtoms_mapAtomsG f hi ho e₂,
      List.map_append]
  | _, _, .tensor e₁ e₂ => by
    simp only [PExpr.mapAtomsG, slotAtoms_tensor, slotAtoms_mapAtomsG f hi ho e₁, slotAtoms_mapAtomsG f hi ho e₂,
      List.map_append, shiftSlots, List.map_map, Function.comp_def]

variable (sw : A → A) (hi : ∀ a, inp (sw a) = out a) (ho : ∀ a, out (sw a) = inp a)

/-- **The reflection of an expression** with every atom exchanged along a map that exchanges its words. -/
def PExpr.flipG : ∀ {u v : List (Fin n)}, PExpr A inp out u v → PExpr A inp out v u
  | _, _, .atom a => castP (hi a) (ho a) (.atom (sw a))
  | _, _, .id w => .id w
  | _, _, .comp f g => .comp (PExpr.flipG g) (PExpr.flipG f)
  | _, _, .tensor (v := v) (u' := u') f g =>
      .comp (.tensor (.id v) (PExpr.flipG g)) (.tensor (PExpr.flipG f) (.id u'))

/-- **The reflection reverses the layers and keeps the slots.** -/
theorem slotAtoms_flipG : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    PExpr.slotAtoms s (PExpr.flipG sw hi ho e) = (PExpr.slotAtoms s e).reverse.map fun l => (l.1, sw l.2)
  | _, _, .atom a => by simp only [PExpr.flipG, slotAtoms_castP]; rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    simp only [PExpr.flipG, slotAtoms_comp, slotAtoms_flipG f, slotAtoms_flipG g, List.reverse_append,
      List.map_append]
  | _, _, .tensor f g => by
    simp only [PExpr.flipG, slotAtoms_comp, slotAtoms_tensor, slotAtoms_flipG f, slotAtoms_flipG g, slotAtoms_id,
      List.reverse_append, List.map_append, shiftSlots, List.nil_append, List.map_nil, List.append_nil, List.map_map,
      Function.comp_def, List.map_reverse]

end Generic

section Rotations

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {X : Type} (lt dl : X → Fin n)
  (cupA capA : List X → X → A) (hci : ∀ l x, inp (cupA l x) = []) (hco : ∀ l x, out (cupA l x) = [dl x, lt x])
  (hpi : ∀ l x, inp (capA l x) = [dl x, lt x]) (hpo : ∀ l x, out (capA l x) = []) (s : Fin n → ℕ)

/-- **The rotation by a letter** with the cup and the cap of the letter given the letters after it. -/
def rotLetterG (rest : List X) (x : X) {r : List (Fin n)} (E : PExpr A inp out [] (lt x :: r)) :
    PExpr A inp out [] (r ++ [lt x]) :=
  .comp (.comp (castP (hci rest x) (hco rest x) (.atom (cupA rest x)))
      (castP (u := [dl x] ++ ([] ++ [lt x])) (v := [dl x] ++ ((lt x :: r) ++ [lt x])) (by simp) (by simp)
        (.tensor (.id [dl x]) (.tensor E (.id [lt x])))))
    (castP (u := [dl x, lt x] ++ (r ++ [lt x])) (v := [] ++ (r ++ [lt x])) rfl (List.nil_append _)
      (.tensor (castP (hpi rest x) (hpo rest x) (.atom (capA rest x))) (.id (r ++ [lt x]))))

/-- **The rotation by a list of letters** with cups and caps given the letters after them. -/
def rotWordG : ∀ (l : List X) {r : List (Fin n)}, PExpr A inp out [] (l.map lt ++ r) →
    PExpr A inp out [] (r ++ l.map lt)
  | [], _, E => castP rfl (by simp) E
  | x :: l, r, E => castP rfl (by simp)
      (rotWordG l (r := r ++ [lt x]) (castP rfl (by simp)
        (rotLetterG lt dl cupA capA hci hco hpi hpo l x (r := l.map lt ++ r) (castP rfl (by simp) E))))

/-- The slot atoms of a rotation by a letter. -/
theorem slotAtoms_rotLetterG (rest : List X) (x : X) {r : List (Fin n)} (E : PExpr A inp out [] (lt x :: r)) :
    PExpr.slotAtoms s (rotLetterG lt dl cupA capA hci hco hpi hpo rest x E) =
      (0, cupA rest x) :: shiftSlots (s (dl x)) (PExpr.slotAtoms s E) ++ [(0, capA rest x)] := by
  simp only [rotLetterG, slotAtoms_comp, slotAtoms_castP, slotAtoms_tensor, slotAtoms_atom, slotAtoms_id,
    shiftSlots, List.map_nil, List.append_nil, strandLen_cons, strandLen_nil, Nat.add_zero, List.cons_append,
    List.nil_append]

/-- **The rotation puts the nested cups first and the caps last**, at the strands of the duals of the letters after
them. -/
theorem slotAtoms_rotWordG : ∀ (l : List X) {r : List (Fin n)} (E : PExpr A inp out [] (l.map lt ++ r)),
    PExpr.slotAtoms s (rotWordG lt dl cupA capA hci hco hpi hpo l E) =
      (tailsMap (fun rest x => (strandLen s (rest.map dl), cupA rest x)) l).reverse ++
        shiftSlots (strandLen s (l.map dl)) (PExpr.slotAtoms s E) ++
          tailsMap (fun rest x => (strandLen s (rest.map dl), capA rest x)) l
  | [], _, E => by simp [rotWordG, slotAtoms_castP, tailsMap, shiftSlots, strandLen_nil]
  | x :: l, r, E => by
    simp only [rotWordG, slotAtoms_castP]
    rw [slotAtoms_rotWordG l]
    simp only [slotAtoms_castP]
    rw [slotAtoms_rotLetterG, slotAtoms_castP]
    simp only [tailsMap, List.reverse_cons, List.map_cons, List.cons_append, List.nil_append, List.append_assoc,
      strandLen_cons]
    simp only [shiftSlots, List.map_cons, List.map_append, List.map_map, Function.comp_def, List.cons_append,
      Nat.add_zero, ← Nat.add_assoc, List.map_nil, List.append_assoc, List.nil_append]
    simp only [Nat.add_comm (strandLen s (l.map dl)) (s (dl x))]

end Rotations

/-- The tails map after mapping the list. -/
theorem tailsMap_map {X Y Z : Type} (f : List Y → Y → Z) (g : X → Y) :
    ∀ L : List X, tailsMap f (L.map g) = tailsMap (fun rest x => f (rest.map g) (g x)) L
  | [] => rfl
  | x :: L => by simp only [List.map_cons, tailsMap, tailsMap_map f g L]

/-- Mapping after the tails map. -/
theorem map_tailsMap {X Y Z : Type} (f : List X → X → Y) (h : Y → Z) :
    ∀ L : List X, (tailsMap f L).map h = tailsMap (fun rest x => h (f rest x)) L
  | [] => rfl
  | x :: L => by simp only [tailsMap, List.map_cons, map_tailsMap f h L]

/-- The tails map of a mapped concatenation. -/
theorem tailsMap_map_append {X Y Z : Type} (f : List Y → Y → Z) (g : X → Y) (L L' : List X) :
    tailsMap f (L.map g ++ L'.map g) = tailsMap (fun rest x => f (rest.map g) (g x)) (L ++ L') := by
  rw [← List.map_append, tailsMap_map]

/-! ## The labelled four-copy expression -/

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] (s nb : Fin T.letters → ℕ) (hs : ∀ x, 0 < s x)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y)) {m R : ℕ}
  (qT : Bool × Fin ((withReaders T.signature).coupons + T.letters) → List (LocalEntry m R × Bool))

/-- The input word of a code. -/
abbrev qInpQ (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) : List (Fin T.letters) :=
  (qCodeWords ρ (o.1, o.2.1)).1

/-- The output word of a code. -/
abbrev qOutQ (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) : List (Fin T.letters) :=
  (qCodeWords ρ (o.1, o.2.1)).2

/-- The code of the reflected atom. -/
def qSwap (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :
    QCode (withReaders T.signature).coupons T.letters (1 + 2 * N) := (!o.1, o.2)

/-- The input of a swapped code is the output of the code. -/
theorem qInpQ_swap (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :
    qInpQ ρ (qSwap o) = qOutQ ρ o := by
  obtain ⟨b, c⟩ := o
  cases b <;> rfl

/-- The output of a swapped code is the input of the code. -/
theorem qOutQ_swap (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :
    qOutQ ρ (qSwap o) = qInpQ ρ o := by
  obtain ⟨b, c⟩ := o
  cases b <;> rfl

/-- The words of a cup or cap code. -/
theorem qCodeWords_cup (b : Bool) (a : Fin T.letters) :
    qCodeWords ρ (b, Fin.natAdd (withReaders T.signature).coupons a) =
      if b then ([qDualLetter ρ a, a], []) else ([], [qDualLetter ρ a, a]) := by
  simp only [qCodeWords, Fin.addCases_right]

/-- The code of a labelled coupon changed along a map that keeps the coupon. -/
def qCouponCode (g : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N) →
    Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))
    (a : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) :
    QCode (withReaders T.signature).coupons T.letters (1 + 2 * N) := (false, qLiftAtom (g a))

/-- The input of a coupon code is the coupon input. -/
theorem qInpQ_coupon (g : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N) →
    Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) (hg : ∀ a, (g a).1 = a.1)
    (a : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) :
    qInpQ ρ (qCouponCode g a) = (withReaders T.signature).input a.1 := by
  simp only [qInpQ, qCouponCode, qLiftAtom]
  rw [qCodeWords_coupon, hg]
  rfl

/-- The output of a coupon code is the coupon output. -/
theorem qOutQ_coupon (g : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N) →
    Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) (hg : ∀ a, (g a).1 = a.1)
    (a : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) :
    qOutQ ρ (qCouponCode g a) = (withReaders T.signature).output a.1 := by
  simp only [qOutQ, qCouponCode, qLiftAtom]
  rw [qCodeWords_coupon, hg]
  rfl

/-- The cup (`b = false`) or cap (`b = true`) of a letter with its label reference, the label references `ctx` and
those of the bent letters after it to its left. -/
def qCupCode (b : Bool) (ctx : List (LabRef (1 + 2 * N))) (rest : List (CompiledLetter N × LabRef (1 + 2 * N)))
    (x : CompiledLetter N × LabRef (1 + 2 * N)) : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N) :=
  (b, qCupAtom (ctx ++ bentLabs (rest.map Prod.snd)) (ρ.letter x.1) x.2)

/-- The input of a cup code is empty. -/
theorem qInpQ_cup (ctx : List (LabRef (1 + 2 * N))) (rest : List (CompiledLetter N × LabRef (1 + 2 * N)))
    (x : CompiledLetter N × LabRef (1 + 2 * N)) : qInpQ ρ (qCupCode ρ false ctx rest x) = [] := by
  simp only [qInpQ, qCupCode, qCupAtom]
  rw [qCodeWords_cup]
  rfl

/-- The output of a cup code is the dual pair of letters. -/
theorem qOutQ_cup (ctx : List (LabRef (1 + 2 * N))) (rest : List (CompiledLetter N × LabRef (1 + 2 * N)))
    (x : CompiledLetter N × LabRef (1 + 2 * N)) :
    qOutQ ρ (qCupCode ρ false ctx rest x) = [ρ.letter (CompiledLetter.dualL x.1), ρ.letter x.1] := by
  simp only [qOutQ, qCupCode, qCupAtom]
  rw [qCodeWords_cup, qDualLetter_letter]
  rfl

/-- The input of a cap code is the dual pair of letters. -/
theorem qInpQ_cap (ctx : List (LabRef (1 + 2 * N))) (rest : List (CompiledLetter N × LabRef (1 + 2 * N)))
    (x : CompiledLetter N × LabRef (1 + 2 * N)) :
    qInpQ ρ (qCupCode ρ true ctx rest x) = [ρ.letter (CompiledLetter.dualL x.1), ρ.letter x.1] := by
  simp only [qInpQ, qCupCode, qCupAtom]
  rw [qCodeWords_cup, qDualLetter_letter]
  rfl

/-- The output of a cap code is empty. -/
theorem qOutQ_cap (ctx : List (LabRef (1 + 2 * N))) (rest : List (CompiledLetter N × LabRef (1 + 2 * N)))
    (x : CompiledLetter N × LabRef (1 + 2 * N)) : qOutQ ρ (qCupCode ρ true ctx rest x) = [] := by
  simp only [qOutQ, qCupCode, qCupAtom]
  rw [qCodeWords_cup]
  rfl

/-- The rotation of an expression of codes by letters with label references. -/
abbrev qRotE (ctx : List (LabRef (1 + 2 * N))) (Lx : List (CompiledLetter N × LabRef (1 + 2 * N)))
    {r : List (Fin T.letters)}
    (E : PExpr (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) (qInpQ ρ) (qOutQ ρ) []
      (Lx.map (fun x => ρ.letter x.1) ++ r)) :
    PExpr (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) (qInpQ ρ) (qOutQ ρ) []
      (r ++ Lx.map (fun x => ρ.letter x.1)) :=
  rotWordG (fun x => ρ.letter x.1) (fun x => ρ.letter (CompiledLetter.dualL x.1)) (qCupCode ρ false ctx)
    (qCupCode ρ true ctx) (qInpQ_cup ρ ctx) (qOutQ_cup ρ ctx) (qInpQ_cap ρ ctx) (qOutQ_cap ρ ctx) Lx E

/-- The coded copy of a labelled expression with its atoms changed along a map that keeps the coupons. -/
abbrev qCopyE (g : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N) →
    Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) (hg : ∀ a, (g a).1 = a.1)
    {u v : List (Fin T.letters)} (P : RefExprL (withReaders T.signature) (1 + 2 * N) u v) :
    PExpr (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) (qInpQ ρ) (qOutQ ρ) u v :=
  PExpr.mapAtomsG (qCouponCode g) (qInpQ_coupon ρ g hg) (qOutQ_coupon ρ g hg) P

/-- The reflection of an expression of codes. -/
abbrev qFlipE {u v : List (Fin T.letters)}
    (E : PExpr (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) (qInpQ ρ) (qOutQ ρ) u v) :
    PExpr (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) (qInpQ ρ) (qOutQ ρ) v u :=
  PExpr.flipG qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) E

/-- Selecting an atom does not change its coupon. -/
theorem qWhichAtom_fst (b : Bool) (a : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) :
    (qWhichAtom b a).1 = a.1 := rfl

/-- Prepending a context to a selected atom does not change its coupon. -/
theorem qPrependWhich_fst (ctx : List (LabRef (1 + 2 * N))) (b : Bool)
    (a : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) :
    (qPrependAtom ctx (qWhichAtom b a)).1 = a.1 := rfl

/-- The letters of `L` and of `L U` with their label references read at the second tuple. -/
abbrev qWhichX (b : Bool) (Lx : List (CompiledLetter N × LabRef (1 + 2 * N))) :
    List (CompiledLetter N × LabRef (1 + 2 * N)) := Lx.map fun p => (p.1, whichLabRef b p.2)

/-- Selecting the letter legs does not change their letters. -/
theorem map_qWhichX (b : Bool) (Lx : List (CompiledLetter N × LabRef (1 + 2 * N))) :
    (qWhichX b Lx).map (fun x => ρ.letter x.1) = (Lx.map Prod.fst).map ρ.letter := by
  simp [List.map_map, Function.comp_def]

/-- **The labelled four-copy expression** of a decorated prefix state on `L U R`, with the letters of `L` and `U`
paired with the label references of their positions: the first copy; the second copy, its atoms with the label
references of the first `L` and of its own bent `L`, rotated by the letters of `L` beside the first `L`; the reflection
of the second copy, its atoms with the label references of the first `L`, the second `U` and the bent second `L U`,
rotated by the letters of `L U` beside the first `L` and the second `U`; the reflection of the first copy. -/
def qCmpExpr (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N))) (r : List (CompiledLetter N))
    (P : RefExprL (withReaders T.signature) (1 + 2 * N) []
      ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter)) :
    PExpr (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) (qInpQ ρ) (qOutQ ρ) [] [] :=
  let l := Lx.map Prod.fst
  let u := Ux.map Prod.fst
  let Ls := Lx.map Prod.snd
  let Us := Ux.map Prod.snd
  let base1 := Ls.map (whichLabRef false)
  let base2 := Ls.map (whichLabRef false) ++ Us.map (whichLabRef true)
  let E0 := qCopyE ρ (qWhichAtom false) (qWhichAtom_fst false) P
  let E1 := qCopyE ρ (fun a => qPrependAtom (base1 ++ bentLabs (Ls.map (whichLabRef true))) (qWhichAtom true a))
    (qPrependWhich_fst _ true) P
  let E2 := qCopyE ρ (fun a => qPrependAtom (base2 ++ bentLabs ((Ls ++ Us).map (whichLabRef true)))
    (qWhichAtom true a)) (qPrependWhich_fst _ true) P
  .comp (.comp (.comp E0
      (castP (u := l.map ρ.letter ++ ([] ++ (u.map ρ.letter ++ r.map ρ.letter))) (u' := (l ++ u ++ r).map ρ.letter)
        (v := l.map ρ.letter ++ (((u.map ρ.letter ++ r.map ρ.letter) ++ l.map ρ.letter) ++
          (u.map ρ.letter ++ r.map ρ.letter)))
        (v' := l.map ρ.letter ++ (((u.map ρ.letter ++ r.map ρ.letter) ++ l.map ρ.letter) ++
          (u.map ρ.letter ++ r.map ρ.letter))) (by simp [l, u]) rfl
        (.tensor (.id (l.map ρ.letter))
          (.tensor (castP rfl (by rw [map_qWhichX])
              (qRotE ρ base1 (qWhichX true Lx) (r := u.map ρ.letter ++ r.map ρ.letter)
                (castP rfl (by rw [map_qWhichX]; simp [u]) E1)))
            (.id (u.map ρ.letter ++ r.map ρ.letter))))))
      (castP (u := (l ++ u).map ρ.letter ++ ((r.map ρ.letter ++ (l ++ u).map ρ.letter) ++ r.map ρ.letter))
        (u' := l.map ρ.letter ++ (((u.map ρ.letter ++ r.map ρ.letter) ++ l.map ρ.letter) ++
          (u.map ρ.letter ++ r.map ρ.letter)))
        (v := (l ++ u).map ρ.letter ++ ([] ++ r.map ρ.letter)) (v' := (l ++ u ++ r).map ρ.letter) (by simp [l, u])
        (by simp [l, u])
        (.tensor (.id ((l ++ u).map ρ.letter))
          (.tensor (qFlipE ρ (castP rfl (by rw [map_qWhichX]; simp [l, u])
              (qRotE ρ base2 (qWhichX true (Lx ++ Ux)) (r := r.map ρ.letter)
                (castP rfl (by rw [map_qWhichX]; simp) E2))))
            (.id (r.map ρ.letter))))))
    (qFlipE ρ E0)

/-- A letter with a label reference as a leg. -/
def qLegX (p : CompiledLetter N × LabRef (1 + 2 * N)) : QLeg T.letters (1 + 2 * N) :=
  (s (ρ.letter p.1), ρ.letter p.1, p.2)

include hsd in
/-- **The coded layers of the labelled four-copy expression are the coded layers of the comparison.** -/
theorem slotAtoms_qCmpExpr (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N))) (r : List (CompiledLetter N))
    (P : RefExprL (withReaders T.signature) (1 + 2 * N) []
      ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter)) :
    PExpr.slotAtoms s (qCmpExpr ρ Lx Ux r P) =
      qCmpCodes (PExpr.slotAtoms s P) (Lx.map (qLegX ρ s)) (Ux.map (qLegX ρ s)) := by
  simp only [qCmpExpr, slotAtoms_comp, slotAtoms_castP, slotAtoms_tensor, slotAtoms_id, slotAtoms_mapAtomsG,
    slotAtoms_flipG, slotAtoms_rotWordG, List.nil_append, qCmpCodes, qCopyCodes, qRotCodes, qRotCaps, qFlipCodes]
  simp [tailsMap_map, tailsMap_map_append, map_tailsMap, List.map_map, Function.comp_def, qWhichX, qCupCode,
    qCouponCode, qSwap, qLegX, qWhichLeg, shiftSlots, strandLen, hsd, List.map_reverse]

/-- The letters of a word paired with the label references of their positions. -/
def qLegXs (w : List (CompiledLetter N)) (ls : List (LabRef (1 + 2 * N))) :
    List (CompiledLetter N × LabRef (1 + 2 * N)) :=
  w.mapIdx fun k x => (x, ls.getD k qNoLab)

/-- The letter legs of a word. -/
theorem qLegsOf_eq (w : List (CompiledLetter N)) (ls : List (LabRef (1 + 2 * N))) :
    qLegsOf ρ s w ls = (qLegXs w ls).map (qLegX ρ s) := by
  apply List.ext_getElem (by simp [qLegsOf, qLegXs])
  intro k h1 h2
  simp [qLegsOf, qLegXs, qLegX]

/-- The letters of the letter legs are the given word. -/
theorem map_fst_qLegXs (w : List (CompiledLetter N)) (ls : List (LabRef (1 + 2 * N))) :
    (qLegXs w ls).map Prod.fst = w := by
  apply List.ext_getElem (by simp [qLegXs])
  intro k h1 h2
  simp [qLegXs]

/-- The code tables agree with the identity readers. -/
theorem qCodeTables_agree_id :
    CodeTablesAgree (qCodeInW ρ s) (qCodeOffs ρ s nb) (qCodeBits ρ nb) nb s (inp := qInpQ ρ) (out := qOutQ ρ)
      (id : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N) → _) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The word of the letter legs splits at any two positions. -/
theorem qLegXs_split (w : List (CompiledLetter N)) (ls : List (LabRef (1 + 2 * N))) (p q : ℕ) :
    w = ((qLegXs w ls).take p).map Prod.fst ++ (((qLegXs w ls).drop p).take q).map Prod.fst ++ w.drop (p + q) := by
  rw [List.map_take, List.map_take, List.map_drop, map_fst_qLegXs, List.append_assoc, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

include hs hsd in
/-- **The template of the comparison of a group is the Q template of the labelled four-copy expression** of the
decorated prefix state before it, on `L U R` with `U` the input of its role and the letters of `L` and `U` paired with
the label references of their positions, the atoms being their codes. -/
theorem qCmpTOf_eq (groups : List (Group N W)) (j : ℕ) (g : Group N W) (hg : groups[j]? = some g)
    {w : List (CompiledLetter N)}
    (hr : runLayers ρ.words [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some w)
    (eb : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩) :
    qCmpTOf ρ s nb qT groups j = qTemplateOf nb s (fun a => qAtomQC qT (id a)) id
      (qCmpExpr ρ ((qLegXs w (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).take g.posOf)
        (((qLegXs w (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).drop g.posOf).take g.role.input.length)
        (w.drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split w _ _ _))
          (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
            (prefixExpr ρ eb) 0 0))) := by
  have hw : (prefixStateL ρ (stdConfig ρ.words) groups j).1 = w :=
    layersStateSL_fst_of_run ρ (stdConfig ρ.words) _ _ _ _ _ w hr
  rw [qTemplateOf_eq_codes nb s (qAtomQC qT) _ _ _ hs id (qCodeTables_agree_id ρ s nb), slotAtoms_qCmpExpr ρ s hsd,
    slotAtoms_castP, ← qPrefixSlots_eq ρ s groups j eb hb]
  simp only [qCmpTOf, qTmpl, qStepCmpCodes, hg, hw, qLegsOf_eq, List.map_take, List.map_drop, id, List.map_id']

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
