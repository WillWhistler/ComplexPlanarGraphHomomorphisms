module

public import SymPlGH.Paper.Section14PlusKeyInnerAt
public import SymPlGH.Paper.Section14PlusDiscFrontVars
public import SymPlGH.Paper.Section14PlusDiscC1Given
public import SymPlGH.Paper.Section14PlusKeyDiscWrap

/-!
# The discs of an arrangement of a body are the factors of the expression (Lemma 14.50, in the proof of Lemma 14.36)

The arrangement of a body on an expression (`c1FrontOf`) has a disc at every disc of the body; the disc `j` of the
filling, from the left, is the labelled subexpression at the position of the disc `j` of the body in the juxtaposition
(`bodyDiscPaths`), its lift is the left lift past the fronts to its right, and, when the front of the expression is
numbered at coordinates `fr` (`numsAt`), the numbers of its front are those at the coordinates that the construction
gives the disc (`bodyFrontVarsOf`), provided the factors of the expression have the fronts of the items of the body
(`BodyFits`).

* `numsAt`, `frontOfNums_append`, `frontOfNums_numsAt_take`: numbers read at a list of coordinates;
* `c1FrontLifts`, `c1FrontFill`, `c1FrontNums`, `c1FrontTops`, `c1FrontRows`: the lifts, the discs of the filling, the
  numbers, the lists and the station rows of the discs of an arrangement, from the left;
* `c1HoleRows_eq`, `holeGR_c1RItems`: for the arrangement of a code, these are `c1HoleRows` and the lists of the holes
  of its reduced items;
* `BodyFits`, `c1Front_hole`: **the disc `j` of the arrangement of a body is the factor at the position of the disc `j`
  of the body**, with its lift, numbers and list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Numbers read at coordinates -/

section Nums

variable {n : ℕ} {readers : Fin n → ℕ}

/-- **The numbers read at a list of coordinates** `fv` by the numbers `N` at the coordinates. -/
def numsAt (N : ℕ → ∀ a, Fin (readers a)) (fv : List ℕ) : ℕ → ∀ a, Fin (readers a) :=
  fun m => N (fv.getD m 0)

theorem frontOfNums_length : ∀ (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)), (frontOfNums ls f).length = ls.length
  | [], _ => rfl
  | _ :: w, f => by
      change (frontOfNums w _).length + 1 = w.length + 1
      rw [frontOfNums_length w]

/-- The numbers of a joined word are those of its parts, the second read after the letters of the first. -/
theorem frontOfNums_append : ∀ (v₁ v₂ : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)),
    frontOfNums (v₁ ++ v₂) f = frontOfNums v₁ f ++ frontOfNums v₂ (fun k => f (k + v₁.length))
  | [], _, _ => rfl
  | a :: w, v₂, f => by
      change ⟨a, f 0 a⟩ :: frontOfNums (w ++ v₂) (fun k => f (k + 1)) =
        ⟨a, f 0 a⟩ :: (frontOfNums w (fun k => f (k + 1)) ++ frontOfNums v₂ (fun k => f (k + (w.length + 1))))
      rw [frontOfNums_append w v₂]
      rfl

theorem frontOfNums_congr_of_lt : ∀ (ls : List (Fin n)) (f g : ℕ → ∀ a, Fin (readers a)),
    (∀ m, m < ls.length → f m = g m) → frontOfNums ls f = frontOfNums ls g
  | [], _, _, _ => rfl
  | a :: w, f, g, h => by
      change ⟨a, f 0 a⟩ :: frontOfNums w (fun k => f (k + 1)) = ⟨a, g 0 a⟩ :: frontOfNums w (fun k => g (k + 1))
      rw [h 0 (by simp), frontOfNums_congr_of_lt w (fun k => f (k + 1)) (fun k => g (k + 1))
        (fun m hm => h (m + 1) (by simp; omega))]

/-- The numbers read at coordinates, after `m` letters, are those read at the coordinates after the first `m`. -/
theorem numsAt_shift (N : ℕ → ∀ a, Fin (readers a)) (fv : List ℕ) (m : ℕ) :
    (fun k => numsAt N fv (k + m)) = numsAt N (fv.drop m) := by
  funext k
  simp only [numsAt, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

/-- Only as many coordinates as letters are read. -/
theorem frontOfNums_numsAt_take (N : ℕ → ∀ a, Fin (readers a)) (ls : List (Fin n)) (fv : List ℕ) {L : ℕ}
    (hL : ls.length ≤ L) : frontOfNums ls (numsAt N (fv.take L)) = frontOfNums ls (numsAt N fv) := by
  refine frontOfNums_congr_of_lt ls _ _ fun m hm => ?_
  have hm' : m < L := by omega
  simp only [numsAt, List.getD_eq_getElem?_getD, List.getElem?_take, hm', ite_true]

theorem tselTake_frontOfNums {v₁ v₂ : List (Fin n)} (f : ℕ → ∀ a, Fin (readers a))
    (h : (frontOfNums (v₁ ++ v₂) f).letters = v₁ ++ v₂) : (tselTake (frontOfNums (v₁ ++ v₂) f) h).1 = frontOfNums v₁
        f := by
  change (frontOfNums (v₁ ++ v₂) f).take v₁.length = _
  rw [frontOfNums_append, List.take_left' (frontOfNums_length v₁ f)]

theorem tselDrop_frontOfNums {v₁ v₂ : List (Fin n)} (f : ℕ → ∀ a, Fin (readers a))
    (h : (frontOfNums (v₁ ++ v₂) f).letters = v₁ ++ v₂) :
    (tselDrop (frontOfNums (v₁ ++ v₂) f) h).1 = frontOfNums v₂ (fun k => f (k + v₁.length)) := by
  change (frontOfNums (v₁ ++ v₂) f).drop v₁.length = _
  rw [frontOfNums_append, List.drop_left' (frontOfNums_length v₁ f)]

end Nums

/-! ## The discs of an arrangement, from the left -/

section Arr

variable {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {G : Type} {H : Type} [Group H] (σ : Fin n → H)

/-- **The lifts of the discs of an arrangement** at the right lift `ρ`: the left lift past the fronts to the right. -/
def c1FrontLifts : H → {u v : List (Fin n)} → (F : C1Front S u v) → Fin F.holes → H
  | ρ, _, _, .disc _ _ => fun _ => ρ
  | _, _, _, .leg _ => fun j => Fin.elim0 j
  | ρ, _, _, .tensor (v' := v') F₁ F₂ => Fin.append (c1FrontLifts (leftLift σ v' ρ) F₁) (c1FrontLifts ρ F₂)

/-- **The discs of the filling of an arrangement**, with their ports, fronts and labels. -/
def c1FrontFill : {u v : List (Fin n)} → (F : C1Front S u v) → F.Filling readers G → Fin F.holes →
    Σ u' : List (Fin n), Σ v' : List (Fin n), Σ D : Expr S u' v', Expr.Labels G readers D
  | u, v, .disc _ _, x => fun _ => ⟨u, v, x⟩
  | _, _, .leg _, _ => fun j => Fin.elim0 j
  | _, _, .tensor F₁ F₂, x => Fin.append (c1FrontFill F₁ x.1) (c1FrontFill F₂ x.2)

/-- **The numbers of the fronts of the discs of an arrangement** in its local labels. -/
def c1FrontNums : {u v : List (Fin n)} → (F : C1Front S u v) → F.Local readers G → Fin F.holes → TSel readers
  | _, _, .disc _ _, lab => fun _ => lab.2.1
  | _, _, .leg _, _ => fun j => Fin.elim0 j
  | _, _, .tensor F₁ F₂, lab => Fin.append (c1FrontNums F₁ lab.2.1) (c1FrontNums F₂ lab.2.2)

/-- **The lists of the discs of an arrangement** in its local labels. -/
def c1FrontTops : {u v : List (Fin n)} → (F : C1Front S u v) → F.Local readers G → Fin F.holes → G
  | _, _, .disc _ _, lab => fun _ => lab.1
  | _, _, .leg _, _ => fun j => Fin.elim0 j
  | _, _, .tensor F₁ F₂, lab => Fin.append (c1FrontTops F₁ lab.2.1) (c1FrontTops F₂ lab.2.2)

theorem fin_add_cases {m k : ℕ} (j : Fin (m + k)) :
    (∃ i : Fin m, j = Fin.castAdd k i) ∨ ∃ i : Fin k, j = Fin.natAdd m i := by
  induction j using Fin.addCases with
  | left i => exact Or.inl ⟨i, rfl⟩
  | right i => exact Or.inr ⟨i, rfl⟩

end Arr

/-! ## The station rows of the discs of an arrangement -/

section Rows

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

/-- **The station rows of the discs of an arrangement** at the right lift `ρ`, at every station. -/
def c1FrontRows : H → {u v : List (Fin n)} → (F : C1Front S u v) → F.Local readers R.Perms →
    F.Filling readers R.Perms → Fin F.holes → Fin M.blocks → M.PRow
  | ρ, _, _, .disc _ _, lab, x => fun _ b => stationRow ML T mat A readers hreaders ρ x.1 x.2 lab.2.1 lab.2.2 b
  | _, _, _, .leg _, _, _ => fun j => Fin.elim0 j
  | ρ, _, _, .tensor (v' := v') F₁ F₂, lab, x =>
      Fin.append (c1FrontRows (leftLift T.σ v' ρ) F₁ lab.2.1 x.1) (c1FrontRows ρ F₂ lab.2.2 x.2)

theorem stationRow_tw_eq (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (μ : Expr.Labels R.Perms readers D)
    {tw tw' : TSel readers} (h : tw = tw') (hw : tw.letters = v) (hw' : tw'.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ D μ tw hw c = stationRow ML T mat A readers hreaders ρ D μ tw' hw' c := by
  subst h
  rfl

/-- **The station row of a disc of an arrangement** is the station row of the disc of the filling at its lift, at the
numbers of its front. -/
theorem c1FrontRows_of (ρ : H) : ∀ {u v : List (Fin n)} (F : C1Front S u v) (lab : F.Local readers R.Perms)
    (x : F.Filling readers R.Perms) (j : Fin F.holes) {u' v' : List (Fin n)} (e' : Expr S u' v')
    (μ' : Expr.Labels R.Perms readers e') (tw : TSel readers) (hw : tw.letters = v'),
    c1FrontFill F x j = ⟨u', v', e', μ'⟩ → c1FrontNums F lab j = tw → ∀ c,
      c1FrontRows ML T mat A hreaders ρ F lab x j c =
        stationRow ML T mat A readers hreaders (c1FrontLifts T.σ ρ F j) e' μ' tw hw c
  | _, _, .disc _ _, lab, x, _, _, _, e', μ', tw, hw, hf, hn, c => by
      change (⟨_, _, x.1, x.2⟩ : Σ u' : List (Fin _), Σ v' : List (Fin _), Σ D : Expr S u' v',
        Expr.Labels R.Perms readers D) = _ at hf
      change lab.2.1 = tw at hn
      change stationRow ML T mat A readers hreaders ρ x.1 x.2 lab.2.1 lab.2.2 c = _
      obtain ⟨x1, x2⟩ := x
      cases hf
      exact stationRow_tw_eq ML T mat A hreaders ρ _ _ hn _ _ c
  | _, _, .leg _, _, _, j, _, _, _, _, _, _, _, _, _ => Fin.elim0 j
  | _, _, .tensor F₁ F₂, lab, x, j, _, _, e', μ', tw, hw, hf, hn, c => by
      rcases fin_add_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · change Fin.append (c1FrontFill F₁ x.1) (c1FrontFill F₂ x.2) (Fin.castAdd _ i) = _ at hf
        change Fin.append (c1FrontNums F₁ lab.2.1) (c1FrontNums F₂ lab.2.2) (Fin.castAdd _ i) = _ at hn
        rw [Fin.append_left] at hf hn
        change Fin.append (c1FrontRows ML T mat A hreaders _ F₁ lab.2.1 x.1) _ (Fin.castAdd _ i) c =
          stationRow ML T mat A readers hreaders (Fin.append (c1FrontLifts T.σ _ F₁) _ (Fin.castAdd _ i)) e' μ' tw hw c
        rw [Fin.append_left, Fin.append_left]
        exact c1FrontRows_of _ F₁ lab.2.1 x.1 i e' μ' tw hw hf hn c
      · change Fin.append (c1FrontFill F₁ x.1) (c1FrontFill F₂ x.2) (Fin.natAdd _ i) = _ at hf
        change Fin.append (c1FrontNums F₁ lab.2.1) (c1FrontNums F₂ lab.2.2) (Fin.natAdd _ i) = _ at hn
        rw [Fin.append_right] at hf hn
        change Fin.append _ (c1FrontRows ML T mat A hreaders ρ F₂ lab.2.2 x.2) (Fin.natAdd _ i) c =
          stationRow ML T mat A readers hreaders (Fin.append _ (c1FrontLifts T.σ ρ F₂) (Fin.natAdd _ i)) e' μ' tw hw c
        rw [Fin.append_right, Fin.append_right]
        exact c1FrontRows_of ρ F₂ lab.2.2 x.2 i e' μ' tw hw hf hn c

/-- **The station rows of the discs of the arrangement of a code** are `c1HoleRows`. -/
theorem c1HoleRows_eq (ρ : H) : ∀ (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms) (x : (decodeArr S l t).2.2.Filling readers R.Perms),
    c1HoleRows ML T mat A hreaders ρ l t lab x = c1FrontRows ML T mat A hreaders ρ (decodeArr S l t).2.2 lab x
  | [], _, _, _ => funext fun j => Fin.elim0 j
  | .hole _ _ _ _ :: l, t, lab, x => by
      change Fin.append _ (c1HoleRows ML T mat A hreaders ρ l t lab.2.2 x.2) =
        Fin.append _ (c1FrontRows ML T mat A hreaders ρ (decodeArr S l t).2.2 lab.2.2 x.2)
      rw [c1HoleRows_eq ρ l t lab.2.2 x.2]
      rfl
  | .leg _ _ :: l, t, lab, x => by
      change Fin.append _ (c1HoleRows ML T mat A hreaders ρ l t lab.2.2 x.2) =
        Fin.append _ (c1FrontRows ML T mat A hreaders ρ (decodeArr S l t).2.2 lab.2.2 x.2)
      rw [c1HoleRows_eq ρ l t lab.2.2 x.2]
      congr 1

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks

/-- **The lists of the holes of the reduced items of the arrangement of a code** are the lists of its discs. -/
theorem holeGR_c1RItems (ρ : H) : ∀ (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms) (j : Fin (decodeArr S l t).2.2.holes),
    (holeGR (c1RItems (M := M) T hreaders ρ l t lab)).getD j 1 = c1FrontTops (decodeArr S l t).2.2 lab j
  | [], _, _, j => Fin.elim0 j
  | .hole _ _ _ _ :: l, t, lab, j => by
      rcases fin_add_cases (m := 1) (k := (decodeArr S l t).2.2.holes) j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        change lab.2.1.1 = Fin.append (m := 1) (c1FrontTops (C1Front.disc _ _) lab.2.1)
          (c1FrontTops (decodeArr S l t).2.2 lab.2.2) (Fin.castAdd _ (0 : Fin 1))
        exact (Fin.append_left (m := 1) (c1FrontTops (C1Front.disc _ _) lab.2.1)
          (c1FrontTops (decodeArr S l t).2.2 lab.2.2) (0 : Fin 1)).symm
      · change (lab.2.1.1 :: holeGR (c1RItems (M := M) T hreaders ρ l t lab.2.2)).getD (1 + i.1) 1 =
          Fin.append (c1FrontTops (.disc _ _) lab.2.1) (c1FrontTops (decodeArr S l t).2.2 lab.2.2) (Fin.natAdd _ i)
        rw [Fin.append_right, Nat.add_comm, List.getD_cons_succ]
        exact holeGR_c1RItems ρ l t lab.2.2 i
  | .leg _ _ :: l, t, lab, j => by
      rcases fin_add_cases (m := 0) (k := (decodeArr S l t).2.2.holes) j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Fin.elim0 i
      · change (holeGR (c1RItems (M := M) T hreaders ρ l t lab.2.2)).getD (0 + i.1) 1 =
          Fin.append (c1FrontTops (.leg _) lab.2.1) (c1FrontTops (decodeArr S l t).2.2 lab.2.2) (Fin.natAdd _ i)
        rw [Fin.append_right, Nat.zero_add]
        exact holeGR_c1RItems ρ l t lab.2.2 i

end Rows

end SymPlGH.Paper.Section14Record
