module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsKinds
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3ClosePlus
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3RotatePlus
public import SymPlGH.Paper.Section14DiscRoot

/-!
# The coordinates of the readers of a pairing (proof of Lemma 14.36)

The coordinates given by a pairing to the letters `Y Y^∨` it pairs are the coordinates of its readers. Written out, the
pairing of a closing is the read cap of a word between the identities of the rest of the front, and its readers are the
layer of readers of the read cap; the pairing of a rotation of `Y` is a chain of read caps of single letters, and its
readers are read in the order of the letters of `Y^∨ Y` (`rotTselM`). This file gives these coordinates and shows that
the readers there are the letters of `Y Y^∨` at their lifts.

* `KindShift`, `kindShift_comp_left`, …, `DiscAt.kindShift`: a subexpression whose labels are those of an expression
  shifted by a coordinate, at a lift;
* `frontKinds_shift`: readers at coordinates of a subexpression are readers at the shifted coordinates;
* `readsSlots_kinds`: the readers of a layer of readers are the letters of its word at their lifts;
* `closeCoords`, `closeTermE_capKinds`: **the readers of the pairing of a closing**;
* `rotCoords`, `rotCapE_kinds`, `rotTermE_capKinds`: **the readers of the pairing of a rotation**, in the order of
  `rotTselM`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record LiftedLetters
open SymPlGH.Record.Direct (readsOn readsSlots readCap wordCap letterCapOf Letter Word dualLetter castSource)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Shifted subexpressions -/

section Shift

variable {L : ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (TL : LiftedLetters RD n H) {S : CouponSignature n}

/-- **A subexpression at a shift**: the labels of `e'` read at the lift `r'` are those of `e` read at `r`, shifted by `o`. -/
def KindShift (r : H) {u v : List (Fin n)} (e : Expr S u v) (o : ℕ) (r' : H) {u' v' : List (Fin n)}
    (e' : Expr S u' v') : Prop :=
  o + Expr.arity e' ≤ Expr.arity e ∧ ∀ j, j < Expr.arity e' → TL.kindAt r e (j + o) = TL.kindAt r' e' j

variable {TL}

theorem kindShift_refl (r : H) {u v : List (Fin n)} (e : Expr S u v) : KindShift TL r e 0 r e :=
  ⟨by omega, fun _ _ => rfl⟩

theorem KindShift.trans {r r₁ r₂ : H} {u v u₁ v₁ u₂ v₂ : List (Fin n)} {e : Expr S u v} {e₁ : Expr S u₁ v₁}
    {e₂ : Expr S u₂ v₂} {o o' : ℕ} (h : KindShift TL r e o r₁ e₁) (h' : KindShift TL r₁ e₁ o' r₂ e₂) :
    KindShift TL r e (o' + o) r₂ e₂ := by
  refine ⟨by have := h.1; have := h'.1; omega, fun j hj => ?_⟩
  rw [show j + (o' + o) = (j + o') + o by omega, h.2 _ (by have := h'.1; omega), h'.2 j hj]

theorem kindShift_comp_left (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) :
    KindShift TL ρ (Expr.comp f g) 1 ρ f :=
  ⟨by simp only [Expr.arity]; omega, fun j hj => TL.kindAt_comp_left ρ f g j hj⟩

theorem kindShift_comp_right (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) :
    KindShift TL ρ (Expr.comp f g) (1 + Expr.arity f) ρ g :=
  ⟨by simp only [Expr.arity]; omega, fun j hj => by
    rw [show j + (1 + Expr.arity f) = (j + Expr.arity f) + 1 by omega, TL.kindAt_comp_right ρ f g _ (by omega),
      Nat.add_sub_cancel]⟩

theorem kindShift_tensor_left (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') :
    KindShift TL ρ (Expr.tensor f g) 1 (leftLift TL.σ v' ρ) f :=
  ⟨by simp only [Expr.arity]; omega, fun j hj => TL.kindAt_tensor_left ρ f g j hj⟩

theorem kindShift_tensor_right (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') :
    KindShift TL ρ (Expr.tensor f g) (1 + Expr.arity f) ρ g :=
  ⟨by simp only [Expr.arity]; omega, fun j hj => by
    rw [show j + (1 + Expr.arity f) = (j + Expr.arity f) + 1 by omega, TL.kindAt_tensor_right ρ f g _ (by omega),
      Nat.add_sub_cancel]⟩

theorem kindShift_castSource (ρ : H) {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    KindShift TL ρ (castSource h e) 0 ρ e := by
  subst h; exact kindShift_refl ρ e

/-- **A disc at a position is a subexpression at the shift of its coordinate**, at its right lift. -/
theorem DiscAt.kindShift {G Z : Type} {readers : Fin n → ℕ} {u' v' : List (Fin n)} {e' : Expr S u' v'}
    {lab' : Z → Expr.Labels G readers e'} {r r' : H} {u v : List (Fin n)} {e : Expr S u v}
    {lab : Z → Expr.Labels G readers e} {p : List Step} {W : List (Fin n)} {o : ℕ}
    (h : DiscAt TL.σ e' lab' r e lab p W o r') : KindShift TL r e o r' e' :=
  ⟨h.arity_le, DiscAt.kindAt TL h⟩

theorem FrontKinds.of_eq {r ρ : H} {u v : List (Fin n)} {e : Expr S u v} {ls ls' : List (Fin n)} {fv : List ℕ}
    (h : ls = ls') (hk : FrontKinds TL e r ρ ls fv) : FrontKinds TL e r ρ ls' fv := h ▸ hk

/-- **Readers at coordinates of a subexpression are readers at the shifted coordinates.** -/
theorem frontKinds_shift {r r' ρ : H} {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'} {o : ℕ}
    (h : KindShift TL r e o r' e') : ∀ (ls : List (Fin n)) (fv : List ℕ), FrontKinds TL e' r' ρ ls fv →
      FrontKinds TL e r ρ ls (fv.map (· + o))
  | [], _, _ => trivial
  | b :: w, [], hk => by
      have := hk.2.1
      simp only [List.getD_nil, kindAt_zero] at this
      exact absurd this (by simp)
  | b :: w, j :: fv, hk => by
      obtain ⟨h1, h2, h3⟩ := hk
      simp only [List.getD_cons_zero] at h1 h2
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.getD_cons_zero]; have := h.1; omega
      · simp only [List.map_cons, List.getD_cons_zero]; rw [h.2 j h1, h2]
      · exact frontKinds_shift h w fv h3

theorem frontKinds_shift' {r r' ρ : H} {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'} {o o' : ℕ}
    (h : KindShift TL r e o r' e') (ho : o = o') (ls : List (Fin n)) (fv : List ℕ) (hk : FrontKinds TL e' r' ρ ls fv) :
    FrontKinds TL e r ρ ls (fv.map (· + o')) := ho ▸ frontKinds_shift h ls fv hk

end Shift

/-! ## The readers of a layer of readers -/

section Reads

variable {L : ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (TL : LiftedLetters RD n H) {S : CouponSignature n}

theorem arity_readsOn : ∀ w : List (Fin n), Expr.arity (readsOn (S := S) w) = 3 * w.length + 1
  | [] => by simp [readsOn, Expr.arity]
  | a :: w => by
      simp only [readsOn, SymPlGH.Record.Direct.arity_castSource, Expr.arity, arity_readsOn w, List.length_cons]
      omega

/-- **The readers of a layer of readers are the letters of its word at their lifts.** -/
theorem readsSlots_kinds : ∀ (w : List (Fin n)) (ρ : H),
    FrontKinds TL (readsOn (S := S) w) ρ ρ w (readsSlots w)
  | [], _ => trivial
  | a :: w, ρ => by
      have hs : KindShift TL ρ (readsOn (S := S) (a :: w)) 0 ρ
          (Expr.tensor (Expr.read (S := S) a) (readsOn (S := S) w)) := kindShift_castSource ρ _ _
      refine ⟨?_, ?_, ?_⟩
      · simp only [readsSlots, List.getD_cons_zero, arity_readsOn, List.length_cons]; omega
      · simp only [readsSlots, List.getD_cons_zero]
        rw [show (2 : ℕ) = 2 + 0 from rfl, hs.2 2 (by simp [Expr.arity, arity_readsOn]; omega)]
        rw [show (2 : ℕ) = 1 + 1 from rfl, TL.kindAt_tensor_left ρ _ _ 1 (by simp [Expr.arity])]
        rfl
      · simp only [readsSlots, List.tail_cons]
        have hr := (kindShift_tensor_right (TL := TL) ρ (Expr.read (S := S) a) (readsOn (S := S) w))
        have := frontKinds_shift (hs.trans hr) w (readsSlots w) (readsSlots_kinds w ρ)
        simpa [Expr.arity, Nat.add_comm] using this

theorem length_readsSlots' (w : List (Fin n)) : (readsSlots w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [readsSlots, ih]

end Reads

/-! ## The readers of the pairing of a closing -/

section Close

variable {L : ExactFieldPresentation} (D₀ : RecordDatum L) (lo : Letter → Fin D₀.letters)
  (hdual : ∀ a, lo (dualLetter a) = D₀.dual (lo a))
  {L' : ExactFieldPresentation} {RD : RecordDatum L'} {H : Type} [Group H] (TL : LiftedLetters RD D₀.letters H)

/-- **The coordinates of the readers of the pairing of a closing of `w`**, in the term `eD` followed by the pairing,
from the coordinate `o` of the term of the pairing: the read slots of `w^∨ w` after the labels of `eD` and of the
identities of `Lm`. -/
def closeCoords {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (w : Word)
    (eD : Expr D₀.signature p (Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm))) (o : ℕ) :
    List ℕ :=
  (readsSlots ((WordNode.dualWord w ++ w).map lo)).map
    (· + (Expr.arity eD + Expr.arity (leafIdent D₀.signature Lm) + 4 + o))

/-- **The readers of the pairing of a closing are the letters of `w^∨ w` at their lifts**: when the term of the pairing
stands at the coordinate `o` of `E` at the right lift `ρ`, the readers at `closeCoords` are the letters of `w^∨ w` from
the left lift past `Rm`. -/
theorem closeTermE_capKinds {u v : List (Fin D₀.letters)} (E : Expr D₀.signature u v) (r₀ ρ : H)
    {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (w : Word)
    (eD : Expr D₀.signature p (Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm))) (o : ℕ)
    (h : KindShift TL r₀ E o ρ (closeTermE D₀ lo hdual Lm Rm w eD)) :
    FrontKinds TL E r₀ (leftLift TL.σ Rm ρ) ((WordNode.dualWord w ++ w).map lo)
      (closeCoords D₀ lo Lm Rm w eD o) := by
  have h1 := kindShift_comp_right (TL := TL) ρ eD (Expr.tensor (leafIdent D₀.signature Lm)
    (Expr.tensor (readCap lo (letterCapOf lo hdual) w) (leafIdent D₀.signature Rm)))
  have h2 := kindShift_tensor_right (TL := TL) ρ (leafIdent D₀.signature Lm)
    (Expr.tensor (readCap lo (letterCapOf lo hdual) w) (leafIdent D₀.signature Rm))
  have h3 := kindShift_tensor_left (TL := TL) ρ (readCap lo (letterCapOf lo hdual) w) (leafIdent D₀.signature Rm)
  have h4 := kindShift_comp_left (TL := TL) (leftLift TL.σ Rm ρ)
    (readsOn (S := D₀.signature) ((WordNode.dualWord w ++ w).map lo))
    (wordCap lo (letterCapOf lo hdual) w)
  have hall := (((h.trans h1).trans h2).trans h3).trans h4
  have := frontKinds_shift hall _ _ (readsSlots_kinds TL ((WordNode.dualWord w ++ w).map lo)
    (leftLift TL.σ Rm ρ))
  unfold closeCoords
  convert this using 2
  funext j
  omega

end Close

/-! ## The readers of the pairing of a rotation -/

section Rotate

variable {L : ExactFieldPresentation} (D₀ : RecordDatum L) (lo : Letter → Fin D₀.letters)
  (hdual : ∀ a, lo (dualLetter a) = D₀.dual (lo a))
  {L' : ExactFieldPresentation} {RD : RecordDatum L'} {H : Type} [Group H] (TL : LiftedLetters RD D₀.letters H)

/-- **The coordinates of the readers of the expanded pairing of a rotation of `Y`**, in the order of `rotTselM`: those
of the readers of the first letter inserted after the dual legs of the other letters. -/
def rotCoords : Word → List ℕ
  | [] => []
  | [x] => (readsSlots ((WordNode.dualWord [x] ++ [x]).map lo)).map (· + 1)
  | x :: y :: Y => pairFront (WordNode.dualWord (y :: Y)).length
      ((rotCoords (y :: Y)).map (· + (1 + Expr.arity (Expr.tensor
        (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo))
        (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature ((y :: Y).map lo)))))))
      ((readsSlots ((WordNode.dualWord [x] ++ [x]).map lo)).map
        (· + (Expr.arity (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo)) + 4)))

theorem length_rotCoords : ∀ Y : Word, (rotCoords D₀ lo hdual Y).length = 2 * Y.length
  | [] => rfl
  | [x] => by simp [rotCoords, length_readsSlots', WordNode.dualWord]
  | x :: y :: Y => by
      have ih := length_rotCoords (y :: Y)
      have hd : (WordNode.dualWord (y :: Y)).length = (y :: Y).length := by simp [WordNode.dualWord]
      have h2 : (readsSlots ((WordNode.dualWord [x] ++ [x]).map lo)).length = 2 := by
        rw [length_readsSlots']; simp [WordNode.dualWord]
      simp only [rotCoords, pairFront, List.length_append, List.length_take, List.length_drop, List.length_map,
        h2, hd, ih]
      simp only [List.length_cons] at ih ⊢
      omega

/-- **The readers of the expanded pairing of a rotation of `Y` are the letters of `Y^∨ Y` at their lifts**, at the
coordinates `rotCoords`, when the letters `x^∨ x` have trivial permutation. -/
theorem rotCapE_kinds (hperm : ∀ (x : Letter) (ρ : H),
      leftLift TL.σ ((WordNode.dualWord [x] ++ [x]).map lo) ρ = ρ) :
    ∀ (Y : Word) (ρ : H), FrontKinds TL (rotCapE D₀ lo hdual Y) ρ ρ (rotWord D₀ lo Y) (rotCoords D₀ lo hdual Y)
  | [], _ => trivial
  | [x], ρ => by
      have h := kindShift_comp_left (TL := TL) ρ
        (readsOn (S := D₀.signature) ((WordNode.dualWord [x] ++ [x]).map lo))
        (wordCap lo (letterCapOf lo hdual) [x])
      exact frontKinds_shift h _ _ (readsSlots_kinds TL _ ρ)
  | x :: y :: Y, ρ => by
      have ih := rotCapE_kinds hperm (y :: Y) ρ
      have hw : rotWord D₀ lo (x :: y :: Y) = (WordNode.dualWord (y :: Y)).map lo ++
          ((WordNode.dualWord [x] ++ [x]).map lo ++ (y :: Y).map lo) := by rw [rotWord]
      have hwr : rotWord D₀ lo (y :: Y) = (WordNode.dualWord (y :: Y)).map lo ++ (y :: Y).map lo := by
        rw [rotWord_mid]; rfl
      have hAl : (WordNode.dualWord (y :: Y)).length = ((WordNode.dualWord (y :: Y)).map lo).length := by
        rw [List.length_map]
      refine FrontKinds.of_eq hw.symm ?_
      simp only [rotCoords]
      unfold pairFront
      rw [hAl]
      set A := (WordNode.dualWord (y :: Y)).map lo with hA
      set B := (y :: Y).map lo with hB
      set P2 := (WordNode.dualWord [x] ++ [x]).map lo with hP2
      set ar := Expr.arity (Expr.tensor (leafIdent D₀.signature A)
        (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature B))) with har
      have hrest : KindShift TL ρ (rotCapE D₀ lo hdual (x :: y :: Y)) (1 + ar) ρ
          (castSource (rotWord_mid D₀ lo y Y) (rotCapE D₀ lo hdual (y :: Y))) :=
        kindShift_comp_right ρ _ _
      have hcast := kindShift_castSource (TL := TL) ρ (rotWord_mid D₀ lo y Y) (rotCapE D₀ lo hdual (y :: Y))
      have hR := FrontKinds.of_eq hwr (frontKinds_shift' (hrest.trans hcast) (show 0 + (1 + ar) = 1 + ar by omega) _ _ ih)
      have hl : KindShift TL ρ (rotCapE D₀ lo hdual (x :: y :: Y)) 1 ρ
          (Expr.tensor (leafIdent D₀.signature A)
            (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature B))) :=
        kindShift_comp_left ρ _ _
      have h2 := kindShift_tensor_right (TL := TL) ρ (leafIdent D₀.signature A)
        (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature B))
      have h3 := kindShift_tensor_left (TL := TL) ρ (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature B)
      have h4 := kindShift_comp_left (TL := TL) (leftLift TL.σ B ρ) (readsOn (S := D₀.signature) P2)
        (wordCap lo (letterCapOf lo hdual) [x])
      have hP := frontKinds_shift' (((hl.trans h2).trans h3).trans h4)
        (show 1 + (1 + (1 + Expr.arity (leafIdent D₀.signature A) + 1)) = Expr.arity (leafIdent D₀.signature A) + 4 by
          omega) _ _ (readsSlots_kinds TL P2 (leftLift TL.σ B ρ))
      have hsp := (frontKinds_append _ _ _).mp hR
      have hlen : A.length ≤ (rotCoords D₀ lo hdual (y :: Y)).length := by
        have := FrontKinds.length_le hR; simp only [List.length_append, List.length_map] at this; omega
      have hP2l : ((readsSlots P2).map (· + (Expr.arity (leafIdent D₀.signature A) + 4))).length = P2.length := by
        rw [List.length_map, length_readsSlots']
      rw [frontKinds_append]
      constructor
      · rw [leftLift_append, hperm x, ← frontKinds_take, List.take_left' (by simp; omega), frontKinds_take]
        exact hsp.1
      · rw [List.drop_left' (by simp; omega), frontKinds_append]
        constructor
        · rw [← frontKinds_take, ← hP2l, List.take_left]
          exact hP
        · rw [← hP2l, List.drop_left]
          exact hsp.2

/-- **The coordinates of the readers of the pairing of a rotation of `Y`**, in the term `eD` followed by the pairing,
from the coordinate `o` of the term of the pairing. -/
def rotTermCoords {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (Y : Word)
    (eD : Expr D₀.signature p (Lm ++ (rotWord D₀ lo Y ++ Rm))) (o : ℕ) : List ℕ :=
  (rotCoords D₀ lo hdual Y).map (· + (Expr.arity eD + Expr.arity (leafIdent D₀.signature Lm) + 3 + o))

/-- **The readers of the pairing of a rotation are the letters of `Y^∨ Y` at their lifts**: when the term of the pairing
stands at the coordinate `o` of `E` at the right lift `ρ`, the readers at `rotTermCoords` are the letters of `Y^∨ Y` from
the left lift past `Rm`. -/
theorem rotTermE_capKinds (hperm : ∀ (x : Letter) (ρ : H),
      leftLift TL.σ ((WordNode.dualWord [x] ++ [x]).map lo) ρ = ρ)
    {u v : List (Fin D₀.letters)} (E : Expr D₀.signature u v) (r₀ ρ : H)
    {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (Y : Word)
    (eD : Expr D₀.signature p (Lm ++ (rotWord D₀ lo Y ++ Rm))) (o : ℕ)
    (h : KindShift TL r₀ E o ρ (rotTermE D₀ lo hdual Lm Rm Y eD)) :
    FrontKinds TL E r₀ (leftLift TL.σ Rm ρ) (rotWord D₀ lo Y) (rotTermCoords D₀ lo hdual Lm Rm Y eD o) := by
  have h1 := kindShift_comp_right (TL := TL) ρ eD (Expr.tensor (leafIdent D₀.signature Lm)
    (Expr.tensor (rotCapE D₀ lo hdual Y) (leafIdent D₀.signature Rm)))
  have h2 := kindShift_tensor_right (TL := TL) ρ (leafIdent D₀.signature Lm)
    (Expr.tensor (rotCapE D₀ lo hdual Y) (leafIdent D₀.signature Rm))
  have h3 := kindShift_tensor_left (TL := TL) ρ (rotCapE D₀ lo hdual Y) (leafIdent D₀.signature Rm)
  have hall := ((h.trans h1).trans h2).trans h3
  have := frontKinds_shift hall _ _ (rotCapE_kinds D₀ lo hdual TL hperm Y (leftLift TL.σ Rm ρ))
  unfold rotTermCoords
  convert this using 2
  funext j
  omega

end Rotate

end SymPlGH.Paper.Section14Record
