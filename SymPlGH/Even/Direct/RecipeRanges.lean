module

public import SymPlGH.Even.Direct.RangeMaps
public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Even.Direct.Compile.CompileShapes

/-!
# A recipe of placed coupons is placed on the ranges

Lemmas 14.20 and 14.23 (a recipe is built
from coupons, identities, cups and caps by composition and tensor product). A typed recipe on words of letters
with placed coordinates whose coupons are placed on the ranges is placed on the ranges with its value as coordinate
matrix (`Expr.rangeMap`): the identity of a word is its range projection, the input of a placed map bends to its
output (`RangeMap.bendInput`), the cup and the cap of a word with its genuine dual are placed (`RangeMap.cup`,
`RangeMap.cap`), composition is the product (`RangeMap.series`) and the tensor product is the parallel composite
(`RangeMap.parallel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'} {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'}
  {current : ℕ → List R.PortCurrent}

/-- **A recipe on the letters `letters`**: every word it reads is a word of these letters. -/
def Expr.OnRangeLetters (ws : WordProgram) (letters : List ℕ) : Expr → Prop
  | .coupon _ s t => (∀ a ∈ ws.word s, a.1 ∈ letters) ∧ ∀ a ∈ ws.word t, a.1 ∈ letters
  | .identity w => ∀ a ∈ ws.word w, a.1 ∈ letters
  | .cup w => ∀ a ∈ ws.word w, a.1 ∈ letters
  | .cap w => ∀ a ∈ ws.word w, a.1 ∈ letters
  | .comp f g => f.OnRangeLetters ws letters ∧ g.OnRangeLetters ws letters
  | .tensor f g => f.OnRangeLetters ws letters ∧ g.OnRangeLetters ws letters

/-- Every coupon of a recipe satisfies `p` at the words it reads. -/
def Expr.CouponsAll (ws : WordProgram) (p : ℕ → Word → Word → Prop) : Expr → Prop
  | .coupon l s t => p l (ws.word s) (ws.word t)
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .comp f g => f.CouponsAll ws p ∧ g.CouponsAll ws p
  | .tensor f g => f.CouponsAll ws p ∧ g.CouponsAll ws p

/-- Every letter of the dual of a word has the name of a letter of the word. -/
theorem mem_dualWord_fst {W : Word} {a : Letter} (h : a ∈ WordNode.dualWord W) : ∃ b ∈ W, b.1 = a.1 := by
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨b, hb, rfl⟩

/-- A recipe on range letters has its source and target letters among them. -/
theorem Expr.OnRangeLetters.ends {ws : WordProgram} {letters : List ℕ} :
    ∀ {e : Expr}, e.OnRangeLetters ws letters →
      (∀ a ∈ e.src ws, a.1 ∈ letters) ∧ ∀ a ∈ e.tgt ws, a.1 ∈ letters
  | .coupon _ _ _, h => h
  | .identity _, h => ⟨h, h⟩
  | .cup _, h => ⟨fun a ha => by simp [Expr.src] at ha, fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · exact h a ha
        · obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
          exact e ▸ h b hb⟩
  | .cap _, h => ⟨fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
          exact e ▸ h b hb
        · exact h a ha,
      fun a ha => by simp [Expr.tgt] at ha⟩
  | .comp f g, h => ⟨(Expr.OnRangeLetters.ends h.1).1, (Expr.OnRangeLetters.ends h.2).2⟩
  | .tensor f g, h => ⟨fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        exacts [(Expr.OnRangeLetters.ends h.1).1 a ha, (Expr.OnRangeLetters.ends h.2).1 a ha],
      fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        exacts [(Expr.OnRangeLetters.ends h.1).2 a ha, (Expr.OnRangeLetters.ends h.2).2 a ha]⟩

/-- **The cap of a word with its genuine dual is placed on the ranges** (Lemma 14.34): on `W^v W`, with the
matrix of the cap, the pairing of an assignment of `W^v` with its reverse on `W`. -/
theorem RangeMap.cap {dim : ℕ → ℕ} {letters : List ℕ}
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0)
    (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length)
    (projection : ∀ n ∈ letters, LetterProjection ι fine embed current dim n)
    (W : Word) (old : ∀ a ∈ W, a.1 ∈ letters) :
    RangeMap R ι fine embed current dim (WordNode.dualWord W ++ W) []
      (fun o i => if o = [] ∧ i.drop W.length = (i.take W.length).reverse then 1 else 0) := by
  have old' : ∀ a ∈ WordNode.dualWord W, a.1 ∈ letters := fun a ha => by
    obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
    exact e ▸ old b hb
  obtain ⟨κ, hκ, Cap, hCap⟩ := exists_placedWordCap empty currentLength projection (WordNode.dualWord W) old'
  have lenV : (WordNode.dualWord W).length = W.length := by simp [WordNode.dualWord]
  have pm := PlacedMap.of_ofFn Cap κ hκ
    (rangeKernel fine embed dim (WordNode.dualWord W ++ WordNode.dualWord (WordNode.dualWord W)) []
      (fun o i => if o = [] ∧ i.drop W.length = (i.take W.length).reverse then 1 else 0)) (fun y z => by
    have hy : y = Fin.elim0 := funext fun k => k.elim0
    subst hy
    rw [← Fin.append_castAdd_natAdd (f := z), hCap]
    congr 1
    rw [List.ofFn_fin_append]
    unfold rangeKernel
    simp only [List.ofFn_zero, sumOver, wordEmbed, one_mul]
    rw [sumOver_append_word]
    refine sumOver_congr _ _ fun x vx => ?_
    rw [sumOver_dualWord]
    have lx : x.length = W.length := by rw [vx.length_eq.symm, lenV]
    rw [← MagicBlocks.sumOver_delta dim (WordNode.dualWord W) x vx (fun x₂ =>
      star (wordEmbed fine embed (WordNode.dualWord W) x₂ (List.ofFn fun i => z (Fin.castAdd _ i))) *
        star (wordEmbed fine embed (WordNode.dualWord (WordNode.dualWord W)) x₂.reverse
          (List.ofFn fun i => z (Fin.natAdd _ i))))]
    refine sumOver_congr _ _ fun x₂ vx₂ => ?_
    have lx₂ : x₂.length = W.length := by rw [vx₂.length_eq.symm, lenV]
    rw [wordEmbed_append_length _ _ x x₂.reverse _ _ vx.length_eq.symm (by simp), star_mul']
    simp only [List.drop_left' lx, List.take_left' lx, true_and]
    by_cases e : x = x₂
    · subst e
      simp
    · have : ¬ x₂.reverse = x.reverse := fun h => e (List.reverse_injective h).symm
      simp [this, e])
  have hcV : (wordCurrent R current (WordNode.dualWord W)).length = (wordFine fine (WordNode.dualWord W)).length :=
    length_wordCurrent_of fun a ha => currentLength a.1 (old' a ha)
  have hcW : (wordCurrent R current (WordNode.dualWord (WordNode.dualWord W))).length =
      (wordFine fine (WordNode.dualWord (WordNode.dualWord W))).length := by
    rw [dualWord_dualWord]
    exact length_wordCurrent_of fun a ha => currentLength a.1 (old a ha)
  simp only [List.ofFn_fin_append, List.ofFn_get, List.ofFn_zero] at pm
  rw [ofFn_currentAt_eq _ hcV, ofFn_currentAt_eq _ hcW, dualWord_dualWord] at pm
  unfold RangeMap
  rw [wordFine_append, wordCurrent_append]
  exact pm

/-- **The input of a map placed on the ranges bends to its output** (Theorem 14.1): a map `U → V` placed on the ranges
gives a state of `V U^v` placed on the ranges, the assignment of `U^v` read reversed. -/
theorem RangeMap.bendInput {dim : ℕ → ℕ} {letters : List ℕ}
    (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length) {U V : Word}
    (hU : ∀ a ∈ U, a.1 ∈ letters) (hV : ∀ a ∈ V, a.1 ∈ letters) {M : List ℕ → List ℕ → K'}
    (h : RangeMap R ι fine embed current dim U V M) :
    RangeMap R ι fine embed current dim [] (V ++ WordNode.dualWord U)
      (fun o _ => M (o.take V.length) ((o.drop V.length).reverse)) := by
  obtain ⟨G, c, hc, hG⟩ := h
  have pm := PlacedMap.of_ofFn G.bendInput c hc
    (rangeKernel fine embed dim [] (V ++ WordNode.dualWord U)
      (fun o _ => M (o.take V.length) ((o.drop V.length).reverse))) (fun y z => by
    have hz : z = Fin.elim0 := funext fun k => k.elim0
    subst hz
    obtain ⟨⟨y₁, w⟩, hyw⟩ := (Fin.appendEquiv _ _).surjective y
    change Fin.append y₁ w = y at hyw
    subst hyw
    have hww : w = (w ∘ Fin.rev) ∘ Fin.rev := funext fun k => by simp
    rw [hww, G.table_bendInput, hG]
    congr 1
    rw [List.ofFn_fin_append, ofFn_comp_rev]
    unfold rangeKernel
    simp only [sumOver]
    rw [sumOver_append_word]
    refine sumOver_congr _ _ fun o vo => ?_
    rw [sumOver_dualWord]
    refine sumOver_congr _ _ fun i vi => ?_
    have lo : o.length = V.length := vo.length_eq.symm
    rw [wordEmbed_append_length _ _ o i.reverse _ _ (by simpa using lo) (by simp),
      wordEmbed_dualWord U i _ vi.length_eq.symm (by simp),
      List.take_left' lo, List.drop_left' lo, List.reverse_reverse]
    simp only [ofFn_comp_rev, List.reverse_reverse, List.ofFn_zero, wordEmbed, star_one, mul_one]
    ring)
  have hcU : (wordCurrent R current U).length = (wordFine fine U).length :=
    length_wordCurrent_of fun a ha => currentLength a.1 (hU a ha)
  have hcV : (wordCurrent R current V).length = (wordFine fine V).length :=
    length_wordCurrent_of fun a ha => currentLength a.1 (hV a ha)
  have e1 : List.ofFn (Fin.append (wordFine fine V).get ((wordFine fine U).get ∘ Fin.rev)) =
      wordFine fine (V ++ WordNode.dualWord U) := by
    rw [List.ofFn_fin_append, ofFn_comp_rev, List.ofFn_get, List.ofFn_get, wordFine_append, wordFine_dualWord]
  have e2 : List.ofFn (Fin.append (currentAt R (wordCurrent R current V) : Fin (wordFine fine V).length → _)
      (fun i : Fin (wordFine fine U).length => -currentAt R (wordCurrent R current U) i.rev)) =
      wordCurrent R current (V ++ WordNode.dualWord U) := by
    have e : (fun i : Fin (wordFine fine U).length => -currentAt R (wordCurrent R current U) i.rev) =
        (Neg.neg ∘ fun i => currentAt R (wordCurrent R current U) i) ∘ Fin.rev := rfl
    rw [List.ofFn_fin_append, e, ofFn_comp_rev, ← List.map_ofFn, ofFn_currentAt_eq _ hcU, ofFn_currentAt_eq _ hcV,
      wordCurrent_append, wordCurrent_dualWord]
  rw [e1, e2] at pm
  exact pm

/-- **The cup of a word with its genuine dual is placed on the ranges** (Theorem 14.1): the range projection of the word
with its input bent. -/
theorem RangeMap.cup {dim : ℕ → ℕ} {letters : List ℕ}
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0)
    (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length)
    (projection : ∀ n ∈ letters, LetterProjection ι fine embed current dim n)
    (W : Word) (old : ∀ a ∈ W, a.1 ∈ letters) :
    RangeMap R ι fine embed current dim [] (W ++ WordNode.dualWord W)
      (fun o i => if i = [] ∧ o.drop W.length = (o.take W.length).reverse then 1 else 0) := by
  refine (RangeMap.bendInput currentLength old old
    (RangeMap.projector empty currentLength projection W old)).congr_valid fun o i _ vi => ?_
  have hi : i = [] := by cases vi; rfl
  subst hi
  exact if_congr ⟨fun h => ⟨rfl, by rw [h, List.reverse_reverse]⟩, fun h => by rw [h.2, List.reverse_reverse]⟩ rfl rfl

/-- **A state placed on the ranges rotates** (Theorem 14.1): the last letter of a state placed on
the ranges moves to the
front, by a cup on the left and a cap on the right. -/
theorem RangeMap.rotate {dim : ℕ → ℕ} {letters : List ℕ}
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0)
    (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length)
    (projection : ∀ n ∈ letters, LetterProjection ι fine embed current dim n)
    (iso : ∀ n ∈ letters, ∀ a b, a < dim n → b < dim n →
      ∑ c : Fin (fine n).length → (Fin q ⊕ Fin q), star (embed n a (List.ofFn c)) * embed n b (List.ofFn c) =
        if a = b then 1 else 0)
    {W : Word} {x : Letter} (hW : ∀ a ∈ W, a.1 ∈ letters) (hx : x.1 ∈ letters) {S : List ℕ → List ℕ → K'}
    (h : RangeMap R ι fine embed current dim [] (W ++ [x]) S) :
    RangeMap R ι fine embed current dim [] (x :: W) (fun o i => S (o.tail ++ [o.headD 0]) i) := by
  set xd : Letter := (x.1, !x.2) with hxd
  have dx : WordNode.dualWord [x] = [xd] := by simp [WordNode.dualWord, hxd]
  have dxd : WordNode.dualWord [xd] = [x] := by simp [WordNode.dualWord, hxd]
  have lx : ∀ a ∈ [x], a.1 ∈ letters := by simpa using hx
  have lxd : ∀ a ∈ [xd], a.1 ∈ letters := by simpa [hxd] using hx
  have lWx : ∀ a ∈ W ++ [x], a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    exacts [hW a h, lx a h]
  have lxxd : ∀ a ∈ [x] ++ [xd], a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    exacts [lx a h, lxd a h]
  -- the state with the dual letter carried along, then the cap
  have S1 := RangeMap.parallel currentLength (fun a ha => by simp at ha) lWx lxd lxd h
    (RangeMap.projector empty currentLength projection [xd] lxd)
  have C1 := RangeMap.cap empty currentLength projection [xd] lxd
  rw [dxd] at C1
  have C2 := RangeMap.parallel currentLength hW hW lxxd (fun a ha => by simp at ha)
    (RangeMap.projector empty currentLength projection W hW) C1
  rw [List.append_assoc] at S1
  have M1 := RangeMap.series iso (fun a ha => by
    rcases List.mem_append.mp ha with h | h
    exacts [hW a h, lxxd a h]) S1 C2
  rw [List.nil_append, List.append_nil] at M1
  -- the cup on the left
  have U1 := RangeMap.cup empty currentLength projection [x] lx
  rw [dx] at U1
  have M2 := RangeMap.parallel currentLength lx lx lxd hW (RangeMap.projector empty currentLength projection [x] lx) M1
  have M3 := RangeMap.series iso lxxd U1 M2
  refine M3.congr_valid fun o i vo vi => ?_
  have hi : i = [] := by cases vi; rfl
  subst hi
  rcases vo with _ | ⟨h0, vw⟩
  rename_i o0 w
  have lw : w.length = W.length := vw.length_eq.symm
  simp only [List.singleton_append, sumOver, List.length_singleton, List.length_nil, List.take_zero, List.drop_zero,
    List.tail_cons, List.headD_cons, List.length_append, List.drop_succ_cons, List.take_succ_cons, List.drop_zero,
    List.take_zero, List.reverse_singleton, true_and, List.cons.injEq, and_true]
  rw [← lw]
  simp only [List.take_length, List.drop_length]
  have inner : ∀ x₂ : ℕ, x₂ < dim x.1 →
      (sumOver dim (W ++ [x, xd]) fun m =>
        ((if w = List.take w.length m then 1 else 0) *
          if True ∧ List.drop 1 (List.drop w.length m) = (List.take 1 (List.drop w.length m)).reverse then 1 else 0) *
        (S (List.take (w.length + 1) m) [] * if List.drop (w.length + 1) m = [x₂] then 1 else 0)) =
      S (w ++ [x₂]) [] := by
    intro x₂ hx₂
    rw [sumOver_append_word]
    have step : ∀ mw, Valid dim W mw → (sumOver dim [x, xd] fun mx =>
        ((if w = List.take w.length (mw ++ mx) then 1 else 0) *
          if True ∧ List.drop 1 (List.drop w.length (mw ++ mx)) =
            (List.take 1 (List.drop w.length (mw ++ mx))).reverse then 1 else 0) *
        (S (List.take (w.length + 1) (mw ++ mx)) [] * if List.drop (w.length + 1) (mw ++ mx) = [x₂] then 1 else 0)) =
        (if w = mw then 1 else 0) * S (mw ++ [x₂]) [] := by
      intro mw vmw
      have lm : mw.length = w.length := by rw [lw]; exact vmw.length_eq.symm
      simp only [sumOver, List.take_left' lm, List.drop_left' lm]
      have tk : ∀ a b : ℕ, (mw ++ [a, b]).take (w.length + 1) = mw ++ [a] := fun a b => by
        rw [← lm, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]; rfl
      have dr : ∀ a b : ℕ, (mw ++ [a, b]).drop (w.length + 1) = [b] := fun a b => by
        rw [← lm, List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left]; rfl
      simp only [tk, dr, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.reverse_singleton, true_and, List.cons.injEq, and_true]
      rw [Finset.sum_eq_single ⟨x₂, hx₂⟩ ?_ (by simp)]
      · rw [Finset.sum_eq_single ⟨x₂, hx₂⟩ ?_ (by simp)]
        · simp
        · intro b _ hb
          have : (b : ℕ) ≠ x₂ := fun h => hb (Fin.ext h)
          simp [this]
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        rcases eq_or_ne (b : ℕ) x₂ with h | h
        · have : ¬ (b : ℕ) = a := fun h' => ha (Fin.ext (by simp; omega))
          simp [this]
        · simp [h]
    rw [sumOver_congr _ _ step]
    exact MagicBlocks.sumOver_delta dim W w vw (fun mw => S (mw ++ [x₂]) [])
  rw [Finset.sum_eq_single ⟨o0, h0⟩ ?_ (by simp)]
  · rw [Finset.sum_eq_single ⟨o0, h0⟩ ?_ (by simp)]
    · simp only [↓reduceIte, one_mul, mul_one]
      exact inner o0 h0
    · intro b _ hb
      have : (b : ℕ) ≠ o0 := fun h => hb (Fin.ext h)
      simp [this]
  · intro a _ ha
    have : ¬ o0 = (a : ℕ) := fun h => ha (Fin.ext h.symm)
    simp [this]

/-- Summing over assignments depends only on the names of the letters. -/
theorem sumOver_congr_fst {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) :
    ∀ {W W' : Word}, W.map Prod.fst = W'.map Prod.fst → ∀ f : List ℕ → M, sumOver dim W f = sumOver dim W' f
  | [], [], _, _ => rfl
  | (n, b) :: W, (n', b') :: W', h, f => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h₂⟩ := h
      simp only [sumOver]
      exact Finset.sum_congr rfl fun i _ => sumOver_congr_fst (M := M) dim h₂ _
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- **A map placed on the ranges moves to words with the same physical data** (Theorem 14.1): the same letters up to
orientation, the same physical words, current words and coordinates. -/
theorem RangeMap.congr_words {dim : ℕ → ℕ} {U U' V V' : Word} {M : List ℕ → List ℕ → K'}
    (sU : U.map Prod.fst = U'.map Prod.fst) (sV : V.map Prod.fst = V'.map Prod.fst)
    (fU : wordFine fine U = wordFine fine U') (fV : wordFine fine V = wordFine fine V')
    (cU : wordCurrent R current U = wordCurrent R current U') (cV : wordCurrent R current V = wordCurrent R current V')
    (eU : ∀ o Y, wordEmbed fine embed U o Y = wordEmbed fine embed U' o Y)
    (eV : ∀ o Y, wordEmbed fine embed V o Y = wordEmbed fine embed V' o Y)
    (h : RangeMap R ι fine embed current dim U V M) : RangeMap R ι fine embed current dim U' V' M := by
  unfold RangeMap at h ⊢
  rw [← fU, ← fV, ← cU, ← cV]
  refine h.congr fun Y Z _ _ => ?_
  unfold rangeKernel
  rw [sumOver_congr_fst dim sV]
  refine sumOver_congr _ _ fun o _ => ?_
  rw [sumOver_congr_fst dim sU]
  refine sumOver_congr _ _ fun i _ => ?_
  rw [eU, eV]

variable (R fine embed current) in
/-- Two oriented letters with the same physical data: the same letter up to orientation, the same physical word,
current word and coordinates. -/
def SamePhysical (a b : Letter) : Prop :=
  a.1 = b.1 ∧ orFine fine a = orFine fine b ∧ orCurrent R current a = orCurrent R current b ∧
    ∀ j c, orEmbed embed a j c = orEmbed embed b j c

/-- Every letter has the same physical form as itself. -/
theorem SamePhysical.refl (a : Letter) : SamePhysical R fine embed current a a :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

/-- **A map placed on the ranges moves to words of letters with the same physical data** (Theorem 14.1). -/
theorem RangeMap.congr_same {dim : ℕ → ℕ} {U U' V V' : Word} {M : List ℕ → List ℕ → K'}
    (hU : List.Forall₂ (SamePhysical R fine embed current) U U')
    (hV : List.Forall₂ (SamePhysical R fine embed current) V V')
    (h : RangeMap R ι fine embed current dim U V M) : RangeMap R ι fine embed current dim U' V' M := by
  have fst : ∀ {W W' : Word}, List.Forall₂ (SamePhysical R fine embed current) W W' →
      W.map Prod.fst = W'.map Prod.fst := by
    intro W W' hW
    induction hW with
    | nil => rfl
    | cons hab _ ih => simp [hab.1, ih]
  have fineEq : ∀ {W W' : Word}, List.Forall₂ (SamePhysical R fine embed current) W W' →
      wordFine fine W = wordFine fine W' := by
    intro W W' hW
    induction hW with
    | nil => rfl
    | cons hab _ ih => simp only [wordFine, List.flatMap_cons] at ih ⊢; rw [hab.2.1, ih]
  have curEq : ∀ {W W' : Word}, List.Forall₂ (SamePhysical R fine embed current) W W' →
      wordCurrent R current W = wordCurrent R current W' := by
    intro W W' hW
    induction hW with
    | nil => rfl
    | cons hab _ ih => simp only [wordCurrent, List.flatMap_cons] at ih ⊢; rw [hab.2.2.1, ih]
  have embEq : ∀ {W W' : Word}, List.Forall₂ (SamePhysical R fine embed current) W W' →
      ∀ o Y, wordEmbed fine embed W o Y = wordEmbed fine embed W' o Y := by
    intro W W' hW
    induction hW with
    | nil => intro o Y; rfl
    | cons hab _ ih =>
        intro o Y
        cases o with
        | nil => rfl
        | cons a as => simp only [wordEmbed, hab.2.1, hab.2.2.2, ih]
  exact RangeMap.congr_words (fst hU) (fst hV) (fineEq hU) (fineEq hV) (curEq hU) (curEq hV) (embEq hU) (embEq hV) h

/-- **A recipe of placed coupons is placed on the ranges** (Section 14): a typed recipe on
words of letters with placed orthonormal coordinates, whose coupons are placed on the ranges, is placed on the ranges
with its value as coordinate matrix. -/
theorem Expr.rangeMap (A : Alphabet K') (ws : WordProgram) {letters : List ℕ}
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0)
    (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length)
    (projection : ∀ n ∈ letters, LetterProjection ι fine embed current A.dim n)
    (iso : ∀ n ∈ letters, ∀ a b, a < A.dim n → b < A.dim n →
      ∑ c : Fin (fine n).length → (Fin q ⊕ Fin q), star (embed n a (List.ofFn c)) * embed n b (List.ofFn c) =
        if a = b then 1 else 0) :
    ∀ e : Expr, e.Typed ws → e.OnRangeLetters ws letters →
      e.CouponsAll ws (fun l U V => RangeMap R ι fine embed current A.dim U V (A.coupon l U V)) →
      RangeMap R ι fine embed current A.dim (e.src ws) (e.tgt ws) (e.eval A ws)
  | .coupon _ _ _, _, _, hc => hc
  | .identity w, _, hl, _ => RangeMap.projector empty currentLength projection (ws.word w) hl
  | .cup w, _, hl, _ => RangeMap.cup empty currentLength projection (ws.word w) hl
  | .cap w, _, hl, _ => RangeMap.cap empty currentLength projection (ws.word w) hl
  | .comp f g, ⟨tf, tg, e⟩, ⟨lf, lg⟩, ⟨cf, cg⟩ => by
      have hf := Expr.rangeMap A ws empty currentLength projection iso f tf lf cf
      have hg := Expr.rangeMap A ws empty currentLength projection iso g tg lg cg
      rw [← e] at hg
      refine (RangeMap.series iso lf.ends.2 hf hg).congr_valid fun o i _ _ => ?_
      simp only [Expr.eval, e, ↓reduceIte]
  | .tensor f g, ⟨tf, tg⟩, ⟨lf, lg⟩, ⟨cf, cg⟩ =>
      RangeMap.parallel currentLength lf.ends.1 lf.ends.2 lg.ends.1 lg.ends.2
        (Expr.rangeMap A ws empty currentLength projection iso f tf lf cf)
        (Expr.rangeMap A ws empty currentLength projection iso g tg lg cg)

end SymPlGH.Record.Direct
