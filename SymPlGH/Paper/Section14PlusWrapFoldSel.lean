module

public import SymPlGH.Paper.Section14PlusWrapFoldNodes
public import SymPlGH.Paper.Section14PlusWrapFoldTab
public import SymPlGH.Paper.Section14PlusStringLetters

/-!
# Lemma 14.36, simultaneous wrap effects of a selected word

The input to an effect is an untyped letter paired with the number of the
selected slot. Duality reverses the list and dualizes the letters, keeping
the slot numbers. Each node stores both orientations for every initial name
bijection and lift. Concatenation, reuse and duality act on these finite values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record.WrapNodes

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations
  SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB)
open PlanarCounting.Statement (ExactFieldPresentation)

section Word

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} (D : RibbonDiagram) (letterOf : ℕ → Fin n) (dualL : Fin n → Fin n)
  {Z Nm G : Type} [Group G] [SMul G Nm] (lv : Z → ℕ → G) (nu : ℕ → Z → Nm)
  (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x)

def numbers (Y : ℕ) (a : G) (z : Z) (l : H) : List ℕ :=
  (stringSelOf D lv nu letterOf slotOf hrc Y a z l).map fun t => t.2.val

theorem numbers_length (Y : ℕ) (a : G) (z : Z) (l : H) :
    (plusNodeWord D letterOf dualL Y).length = (numbers D letterOf lv nu slotOf hrc Y a z l).length := by
  induction Y using Nat.strong_induction_on generalizing a l with
  | _ Y ih =>
    unfold numbers at *
    rw [selOf_eq, plusNodeWord_eq]
    cases hy : D.progNode Y with
    | empty => rfl
    | leaf => rfl
    | cat i j =>
      by_cases h : i < Y ∧ j < Y
      · simp only [h, and_self, ↓reduceDIte, List.map_append, List.length_append]
        exact congrArg₂ Nat.add (ih i h.1 _ _) (ih j h.2 _ _)
      · by_cases h' : i < Y ∧ j = Y
        · obtain ⟨hi, rfl⟩ := h'
          simp only [hi, lt_irrefl, and_false, and_self, ↓reduceDIte]
          exact ih i hi _ _
        · simp [h,h']
    | dual i =>
      by_cases h : i < Y
      · simp only [h, ↓reduceDIte, dualSel, List.length_map, List.length_reverse]
        simpa only [List.length_map] using ih i h (a * D.bSlot (lv z) Y 0 i) (nodePerm (T := T) D letterOf i * l)
      · simp [h]

def selected (Y : ℕ) (a : G) (z : Z) (l : H) : List (Fin n × ℕ) :=
  (plusNodeWord D letterOf dualL Y).zip (numbers D letterOf lv nu slotOf hrc Y a z l)

theorem selected_eq (Y : ℕ) (a : G) (z : Z) (l : H) :
    selected D letterOf dualL lv nu slotOf hrc Y a z l =
      match D.progNode Y with
      | .empty => []
      | .leaf => [(letterOf Y, (slotOf Y (a • nu Y z) ((T.σ (letterOf Y))⁻¹ * l)).val)]
      | .cat i j =>
          if i < Y ∧ j < Y then
            selected D letterOf dualL lv nu slotOf hrc i (a * D.bSlot (lv z) Y 0 i) z
              ((nodePerm (T := T) D letterOf j)⁻¹ * l) ++
            selected D letterOf dualL lv nu slotOf hrc j (a * D.bSlot (lv z) Y 1 j) z l
          else if i < Y ∧ j = Y then
            selected D letterOf dualL lv nu slotOf hrc i (a * D.bSlot (lv z) Y 0 i) z l
          else []
      | .dual i =>
          if i < Y then
            (selected D letterOf dualL lv nu slotOf hrc i (a * D.bSlot (lv z) Y 0 i) z
              (nodePerm (T := T) D letterOf i * l)).reverse.map (Prod.map dualL id)
          else [] := by
  unfold selected numbers
  rw [selOf_eq, plusNodeWord_eq]
  cases hy : D.progNode Y with
  | empty => rfl
  | leaf => rfl
  | cat i j =>
    by_cases h : i < Y ∧ j < Y
    · simp only [h, and_self, ↓reduceDIte, ↓reduceIte, List.map_append]
      exact List.zip_append (numbers_length D letterOf dualL lv nu slotOf hrc i _ z _)
    · by_cases h' : i < Y ∧ j = Y
      · simp [h']
      · simp [h,h']
  | dual i =>
    by_cases h : i < Y
    · have hLen := numbers_length D letterOf dualL lv nu slotOf hrc i (a * D.bSlot (lv z) Y 0 i) z
          (nodePerm (T := T) D letterOf i * l)
      unfold numbers at hLen
      simp only [h, ↓reduceIte, ↓reduceDIte, dualSel, List.map_map, List.zip_map_left]
      rw [show ∀ (p : List (Fin n)) (t : List ℕ), p.length = t.length →
            (p.zip t).reverse = p.reverse.zip t.reverse from
        fun _ _ hh => List.reverse_zipWith hh, List.map_reverse] <;> first | rfl | exact hLen
    · simp [h]

end Word

section Effects

abbrev EffPair (K U : Type) := WrapEffect K U × WrapEffect K U

abbrev EffVal (G H K U : Type) := G → H → EffPair K U

abbrev EffParam (G H K U : Type) := G × G × H × H × EffVal G H K U

variable {G H K U : Type} [Group G] [Group H]

def effNil : EffVal G H K U := fun _ _ => (WrapEffect.empty, WrapEffect.empty)

def effLeaf (e : EffParam G H K U) : EffVal G H K U := e.2.2.2.2

def effJoin (e : EffParam G H K U) (p q : EffVal G H K U) : EffVal G H K U :=
  fun a l => WrapEffect.pairCat (p (a * e.1) (e.2.2.2.1⁻¹ * l)) (q (a * e.2.1) l)

def effReuse (e : EffParam G H K U) (p : EffVal G H K U) : EffVal G H K U :=
  fun a l => p (a * e.1) l

def effRev (e : EffParam G H K U) (p : EffVal G H K U) : EffVal G H K U :=
  fun a l => (p (a * e.1) (e.2.2.1 * l)).swap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} [Finite H]
  {T : LiftedLetters R n H} (D : RibbonDiagram) (letterOf : ℕ → Fin n) (dualL : Fin n → Fin n)
  {Z Nm : Type} [SMul G Nm] (lv : Z → ℕ → G) (nu : ℕ → Z → Nm)
  (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x)
  (z : Z) {A : Type} (outer : Fin n × ℕ → K → K) (readB : Fin n × ℕ → K → A) (upd : U → A → U)

/-- Input at a node: two name permutations, two child permutations, and
the finite effect at the letter for every name and lift. -/
def effParamAt (i : ℕ) : EffParam G H K U :=
  let x := (D.slotChild i 0).getD 0
  let y := (D.slotChild i 1).getD 0
  (D.bSlot (lv z) i 0 x, D.bSlot (lv z) i 1 y,
    nodePerm (T := T) D letterOf x, nodePerm (T := T) D letterOf y,
    fun a l => WrapEffect.both outer readB upd (Prod.map dualL id)
      [(letterOf i, (slotOf i (a • nu i z) ((T.σ (letterOf i))⁻¹ * l)).val)])

def effValAt (i : ℕ) : EffVal G H K U :=
  fun a l => WrapEffect.both outer readB upd (Prod.map dualL id)
    (selected D letterOf dualL lv nu slotOf hrc i a z l)

theorem eff_spec (hd : Function.Involutive dualL) :
    Spec effNil effLeaf effJoin effReuse effRev D
      (effParamAt D letterOf dualL lv nu slotOf z outer readB upd)
      (effValAt D letterOf dualL lv nu slotOf hrc z outer readB upd) := by
  intro i
  funext a l
  unfold effValAt
  rw [selected_eq]
  cases h : D.progNode i with
  | empty => rfl
  | leaf => rfl
  | cat x y =>
    by_cases hx : x < i
    · by_cases hy : y < i
      · simp only [hx,hy,and_self,↓reduceIte,WrapEffect.both_append,effJoin,effParamAt,
          RibbonDiagram.slotChild,h,Option.getD_some]
      · by_cases he : y = i
        · subst y
          simp only [hx,lt_irrefl,and_false,and_self,↓reduceIte,effReuse,effParamAt,
            RibbonDiagram.slotChild,h,Option.getD_some]
        · simp only [hx, hy, he, and_false, ↓reduceIte]
          rfl
    · simp only [hx, false_and, ↓reduceIte]
      rfl
  | dual x =>
    by_cases hx : x < i
    · have hdual : Function.Involutive (Prod.map dualL (id : ℕ → ℕ)) := by
        rintro ⟨b, j⟩
        simp [hd b]
      simp only [hx, ↓reduceIte, WrapEffect.both_dual outer readB upd hdual, effRev, effParamAt,
        RibbonDiagram.slotChild,h,Option.getD_some]
    · simp only [hx, ↓reduceIte]
      rfl

end Effects

section Prog

set_option synthInstance.maxSize 4096

variable {G H K U I : Type} [Group G] [Group H] [Fintype G] [Fintype H] [Fintype K] [Fintype U]
  [DecidableEq G] [DecidableEq H] [DecidableEq K] [DecidableEq U]
  {eI : BitEncoding I} (nodesP : Program I (List NodeC) eI (listBitEncoding NodeB))
  (pP : Program (I × ℕ) (EffParam G H K U) (prodBitEncoding eI NB) (finTypeBits _))

def effTableP : Program I (List (EffVal G H K U)) eI (listBitEncoding (finTypeBits _)) :=
  tableP effNil effLeaf effJoin effReuse effRev nodesP pP

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ}
  {T : LiftedLetters R n H} (D : RibbonDiagram) (letterOf : ℕ → Fin n) (dualL : Fin n → Fin n)
  {Z Nm : Type} [SMul G Nm] (lv : Z → ℕ → G) (nu : ℕ → Z → Nm)
  (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x)
  (z : Z) {A : Type} (outer : Fin n × ℕ → K → K) (readB : Fin n × ℕ → K → A) (upd : U → A → U)

theorem effTableP_getD (hd : Function.Involutive dualL) (x : I)
    (hn : nodesP.run x = D.nodes.map PNode.code)
    (hp : ∀ i, pP.run (x,i) = effParamAt D letterOf dualL lv nu slotOf z outer readB upd i)
    (Y : ℕ) (a : G) (l : H) :
    ((effTableP nodesP pP).run x).getD Y effNil a l =
      WrapEffect.both outer readB upd (Prod.map dualL id) (selected D letterOf dualL lv nu slotOf hrc Y a z l) := by
  unfold effTableP
  rw [tableP_getD _ _ _ _ _ _ _ _ nodesP pP
    (eff_spec D letterOf dualL lv nu slotOf hrc z outer readB upd hd) x hn hp Y]
  rfl

end Prog


end SymPlGH.Paper.Section14Record.WrapNodes
