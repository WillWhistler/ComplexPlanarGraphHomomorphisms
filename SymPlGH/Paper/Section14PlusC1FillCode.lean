module

public import SymPlGH.Paper.Section14PlusValueFold
public import SymPlGH.Even.Direct.ConsistentCompletion

/-!
# The code of the completion of prescribed labels read off the nodes (proof of Lemma 14.36)

The completion `fillL` of prescribed labels at a right lift gives every coupon its prescribed member, every reader its
prescribed slot and every composite and tensor product the list its arms force under the twists of the lifts. Its
code is read off the nodes of the expression in prefix order, each with its prescription, in two passes with finitely
many stack letters:

* from right to left (`fillStep1`), every node leaves the permutations of its two words, the top label of its
  completion as a function of the right lift and, at a tensor product, the permutation of the output of its right arm
  (`fillFold1`: the letter `fillVal`);
* from left to right (`fillStep2`), the right lifts of the nodes, passed down from the root (`fillFold2`).

The letter at a node is read off the annotation of the first pass at the node and its right lift; the slot of a reader
off the prescription (`fillCodes_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} (N : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H] (σ : Fin n → H)
  {G : Type} [Group G] [Fintype G] [DecidableEq G] {d : ℕ} (code : G ↪ Fin d) {readers : Fin n → ℕ}
  (hpos : ∀ a, 0 < readers a) (act : H → G → G) (hr : ∀ a, readers a ≤ d)

/-- **The annotation of a node**: the permutations of its input and output words, the top label of its completion as
a function of the right lift, and at a tensor product the permutation of the output word of its right arm. -/
abbrev FillVal (H G : Type) : Type := H × H × (H → G) × H

/-- The twist of a node from the permutations of its words. -/
def fillTwistP (pu pv ρ : H) : H := (pv⁻¹ * ρ)⁻¹ * (pu⁻¹ * ρ)

omit [Fintype H] [DecidableEq H] in
theorem nodeTwist_eq_fillTwistP (u v : List (Fin n)) (ρ : H) :
    nodeTwist σ u v ρ = fillTwistP (wordPerm σ u) (wordPerm σ v) ρ := rfl

variable (S) in
/-- **The first step** at a node with its prescription and the two top letters. -/
def fillStep1 (t : NTok n S.coupons N × Option (Fin d) × (FillVal H G × FillVal H G)) :
    Fin 3 × Option (FillVal H G) :=
  let a := t.2.2.1
  let b := t.2.2.2
  match t.1 with
  | .coupon k => (0, some (wordPerm σ (S.input k), wordPerm σ (S.output k),
      fun _ => ((t.2.1.map (decMember code)).getD 1), 1))
  | .idw w => (0, some (wordPerm σ w.1, wordPerm σ w.1, fun _ => 1, 1))
  | .read x => (0, some (wordPerm σ [x], wordPerm σ [x], fun _ => 1, 1))
  | .rslot => (0, none)
  | .comp => (2, some (a.1, b.2.1, fun ρ => b.2.2.1 ρ * act (fillTwistP a.2.1 b.2.1 ρ) (a.2.2.1 ρ), 1))
  | .tensor => (2, some (b.1 * a.1, b.2.1 * a.2.1,
      fun ρ => a.2.2.1 (b.2.1⁻¹ * ρ) * act (fillTwistP a.1 a.2.1 (b.2.1⁻¹ * ρ)) (b.2.2.1 ρ), b.2.1))
  | .bad => (0, some (1, 1, fun _ => 1, 1))

/-- The letter read where the stack is too short. -/
def fillDflt1 : FillVal H G := (1, 1, fun _ => 1, 1)

variable (S) in
/-- **The second step** at a node with its annotation and the right lift on top. -/
def fillStep2 (t : NTok n S.coupons N × FillVal H G × (H × H)) : Fin 3 × Option H :=
  match t.1 with
  | .comp => (0, some t.2.2.1)
  | .tensor => (0, some (t.2.1.2.2.2⁻¹ * t.2.2.1))
  | .rslot => (0, none)
  | _ => (1, none)

/-! ## The nodes with their prescriptions -/

/-- **The nodes of an expression in prefix order with their prescriptions.** -/
def fillToks : (ℕ → Option (Fin d)) → ∀ {u v : List (Fin n)}, Expr S u v → List (NTok n S.coupons N × Option (Fin d))
  | pres, _, _, .coupon k => [(.coupon k, pres 0)]
  | pres, _, _, .id w => [(idTok (S₀ := S) N w, pres 0)]
  | pres, _, _, .read a => [(.read a, pres 0), (.rslot, pres 1)]
  | pres, _, _, .comp f g => (.comp, pres 0) :: (fillToks (fun i => pres (i + 1)) f ++
      fillToks (fun i => pres (i + (1 + Expr.arity f))) g)
  | pres, _, _, .tensor f g => (.tensor, pres 0) :: (fillToks (fun i => pres (i + 1)) f ++
      fillToks (fun i => pres (i + (1 + Expr.arity f))) g)

theorem fillToks_length : ∀ (pres : ℕ → Option (Fin d)) {u v : List (Fin n)} (e : Expr S u v),
    (fillToks N pres e).length = Expr.arity e
  | _, _, _, .coupon _ => rfl
  | _, _, _, .id _ => rfl
  | _, _, _, .read _ => rfl
  | pres, _, _, .comp f g => by
      simp [fillToks, Expr.arity, fillToks_length _ f, fillToks_length _ g]; omega
  | pres, _, _, .tensor f g => by
      simp [fillToks, Expr.arity, fillToks_length _ f, fillToks_length _ g]; omega

theorem fillToks_eq : ∀ (pres : ℕ → Option (Fin d)) {u v : List (Fin n)} (e : Expr S u v),
    fillToks N pres e = (preN N e).mapIdx fun i t => (t, pres i)
  | _, _, _, .coupon _ => rfl
  | _, _, _, .id _ => rfl
  | _, _, _, .read _ => rfl
  | pres, _, _, .comp f g => by
      simp only [fillToks, fillToks_eq _ f, fillToks_eq _ g, preN, List.mapIdx_cons, List.mapIdx_append,
        length_preN]
      congr 3; funext i t; congr 2; omega
  | pres, _, _, .tensor f g => by
      simp only [fillToks, fillToks_eq _ f, fillToks_eq _ g, preN, List.mapIdx_cons, List.mapIdx_append,
        length_preN]
      congr 3; funext i t; congr 2; omega

/-! ## The first pass -/

/-- The permutation of the output of the right arm of a tensor product; `1` at any other node. -/
def fillRightP : ∀ {u v : List (Fin n)}, Expr S u v → H
  | _, _, .tensor (v' := v') _ _ => wordPerm σ v'
  | _, _, _ => 1

/-- **The annotation of an expression** at a prescription. -/
def fillVal (pres : ℕ → Option (Fin d)) {u v : List (Fin n)} (e : Expr S u v) : FillVal H G :=
  (wordPerm σ u, wordPerm σ v, fun ρ => Expr.top e (fillL σ code hpos act pres ρ e), fillRightP σ e)

variable (S) in
/-- One step of the first pass. -/
abbrev fillS1 : List (FillVal H G) → NTok n S.coupons N × Option (Fin d) → List (FillVal H G) :=
  fun st t => finStackStep fillDflt1 (fun x : (NTok n S.coupons N × Option (Fin d)) × (FillVal H G × FillVal H G) =>
    fillStep1 S N σ code act (x.1.1, x.1.2, x.2)) st t

omit [Group H] [Fintype H] [DecidableEq H] [Group G] [Fintype G] [DecidableEq G] in
private theorem fold1_cons {α : Type} (f : List (FillVal H G) → α → List (FillVal H G)) (a : α) (ts : List α)
    (s : List (FillVal H G)) : (a :: ts).reverse.foldl f s = f (ts.reverse.foldl f s) a := by
  rw [List.reverse_cons, List.foldl_append]; rfl

omit [Group H] [Fintype H] [DecidableEq H] [Group G] [Fintype G] [DecidableEq G] in
private theorem fold1_append {α : Type} (f : List (FillVal H G) → α → List (FillVal H G)) (ts us : List α)
    (s : List (FillVal H G)) : (ts ++ us).reverse.foldl f s = ts.reverse.foldl f (us.reverse.foldl f s) := by
  rw [List.reverse_append, List.foldl_append]

omit [Fintype H] in
/-- **The first pass leaves the annotation of an expression** whose identities are short. -/
theorem fillFold1 : ∀ (pres : ℕ → Option (Fin d)) {u v : List (Fin n)} (e : Expr S u v), Narrow N e →
    ∀ st, (fillToks N pres e).reverse.foldl (fillS1 S N σ code act) st =
      fillVal σ code hpos act pres e :: st
  | pres, _, _, .coupon k, _, st => by
      simp [fillToks, fillS1, finStackStep, fillStep1, pushOf, fillVal, fillL, Expr.top, fillRightP]
  | pres, _, _, .id w, hn, st => by
      have hw : w.length ≤ N := hn
      simp [fillToks, idTok, hw, fillS1, finStackStep, fillStep1, pushOf, fillVal, fillL, Expr.top, fillRightP]
  | pres, _, _, .read a, _, st => by
      simp [fillToks, fillS1, finStackStep, fillStep1, pushOf, fillVal, fillL, Expr.top, fillRightP]
  | pres, _, _, .comp f g, hn, st => by
      rw [fillToks, fold1_cons, fold1_append, fillFold1 _ g hn.2.2.2, fillFold1 _ f hn.2.2.1]
      simp [fillS1, finStackStep, fillStep1, pushOf, fillVal, fillL, Expr.top, fillRightP, nodeTwist_eq_fillTwistP]
  | pres, _, _, .tensor f g, hn, st => by
      rw [fillToks, fold1_cons, fold1_append, fillFold1 _ g hn.2.2.2, fillFold1 _ f hn.2.2.1]
      simp [fillS1, finStackStep, fillStep1, pushOf, fillVal, fillL, Expr.top, fillRightP, nodeTwist_eq_fillTwistP,
        leftLift, wordPerm_append]

/-! ## The two passes over a list of nodes -/

/-- The node read past the end of the list. -/
def fillTokDflt : NTok n S.coupons N × Option (Fin d) := (.bad, none)

/-- **The annotation at the position `k`**: the top letter left by the first pass over the nodes from `k` on. -/
def fillAnn (toks : List (NTok n S.coupons N × Option (Fin d))) (k : ℕ) : FillVal H G :=
  ((toks.drop k).reverse.foldl (fillS1 S N σ code act) []).getD 0 fillDflt1

/-- The nodes with their annotations. -/
def fillToks2 (toks : List (NTok n S.coupons N × Option (Fin d))) : List (NTok n S.coupons N × FillVal H G) :=
  toks.mapIdx fun k t => (t.1, fillAnn N σ code act toks k)

variable (S) in
/-- One step of the second pass. -/
abbrev fillS2 : List H → NTok n S.coupons N × FillVal H G → List H :=
  fun st t => finStackStep (1 : H) (fun x : (NTok n S.coupons N × FillVal H G) × (H × H) =>
    fillStep2 S N (x.1.1, x.1.2, x.2)) st t

/-- **The right lift at the position `k`**: the top letter of the second pass over the nodes before `k`, from the
right lift `ρ₀` of the root. -/
def fillLift (toks : List (NTok n S.coupons N × Option (Fin d))) (ρ₀ : H) (k : ℕ) : H :=
  (((fillToks2 N σ code act toks).take k).foldl (fillS2 S N) [ρ₀]).getD 0 1

/-- **The letter at the position `k`**: at the slot of a reader the slot prescribed, read as a letter; elsewhere the
code of the top label of the annotation at the right lift. -/
def fillCodeAt (toks : List (NTok n S.coupons N × Option (Fin d))) (ρ₀ : H) (k : ℕ) : Fin d :=
  match (toks.getD k (fillTokDflt N)).1 with
  | .rslot => match (toks.getD (k - 1) (fillTokDflt N)).1 with
    | .read a => Expr.readerLetter hr ((((toks.getD k (fillTokDflt N)).2).map (decSlot hpos a)).getD ⟨0, hpos a⟩)
    | _ => code 1
  | _ => code ((fillAnn N σ code act toks k).2.2.1 (fillLift N σ code act toks ρ₀ k))

/-- **The code of the completion read off the nodes.** -/
def fillCodes (toks : List (NTok n S.coupons N × Option (Fin d))) (ρ₀ : H) : List (Fin d) :=
  (List.range toks.length).map (fillCodeAt N σ code hpos act hr toks ρ₀)

omit [Fintype H] in
theorem fillAnn_eq {toks : List (NTok n S.coupons N × Option (Fin d))} {m : ℕ} {pres : ℕ → Option (Fin d)}
    {u v : List (Fin n)} {e : Expr S u v} (hn : Narrow N e) {post : List (NTok n S.coupons N × Option (Fin d))}
    (hd : toks.drop m = fillToks N pres e ++ post) : fillAnn N σ code act toks m = fillVal σ code hpos act pres e := by
  unfold fillAnn
  rw [hd, fold1_append, fillFold1 N σ code hpos act pres e hn]
  rfl

omit [Group H] [Fintype H] [DecidableEq H] [Group G] [Fintype G] [DecidableEq G] in
theorem getD_of_drop {α : Type} {l : List α} {m : ℕ} {l' : List α} (hd : l.drop m = l') (j : ℕ) (x : α) :
    l.getD (m + j) x = l'.getD j x := by
  rw [← hd, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

omit [Group H] [Fintype H] [DecidableEq H] [Group G] [Fintype G] [DecidableEq G] in
theorem foldl_take_succ {α β : Type} (f : β → α → β) (b : β) {l : List α} {m : ℕ} (h : m < l.length) :
    (l.take (m + 1)).foldl f b = f ((l.take m).foldl f b) l[m] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.foldl_append]
  rfl

omit [Fintype H] in
theorem fillToks2_getElem (toks : List (NTok n S.coupons N × Option (Fin d))) {m : ℕ}
    (h : m < (fillToks2 N σ code act toks).length) :
    (fillToks2 N σ code act toks)[m] = ((toks[m]'(by simpa [fillToks2] using h)).1, fillAnn N σ code act toks m) := by
  simp [fillToks2]

omit [Fintype H] in
theorem fillToks2_length (toks : List (NTok n S.coupons N × Option (Fin d))) :
    (fillToks2 N σ code act toks).length = toks.length := by
  simp [fillToks2]

omit [Fintype H] in
/-- **The two passes at an expression standing in the list of nodes at the position `m`**, with the right lift `ρ`
on top of the stack of the second pass: the letters at its positions are the code of its completion at `ρ`, and the
second pass past it leaves the rest of the stack. -/
theorem fillCodes_ctx (ρ₀ : H) (toks : List (NTok n S.coupons N × Option (Fin d))) :
    ∀ (pres : ℕ → Option (Fin d)) {u v : List (Fin n)} (e : Expr S u v), Narrow N e →
    ∀ (m : ℕ) (post : List (NTok n S.coupons N × Option (Fin d))), toks.drop m = fillToks N pres e ++ post →
    ∀ (ρ : H) (S' : List H), ((fillToks2 N σ code act toks).take m).foldl (fillS2 S N) [ρ₀] = ρ :: S' →
      (∀ k, k < Expr.arity e → fillCodeAt N σ code hpos act hr toks ρ₀ (m + k) =
        (Expr.encode code hr e (fillL σ code hpos act pres ρ e)).getD k (code 1)) ∧
      ((fillToks2 N σ code act toks).take (m + Expr.arity e)).foldl (fillS2 S N) [ρ₀] = S'
  | pres, _, _, .coupon k, hn, m, post, hd, ρ, S', hs => by
      have hlen : m < toks.length := by
        have := congrArg List.length hd; simp [fillToks] at this; omega
      have hg := getD_of_drop hd 0 (fillTokDflt N)
      have ha := fillAnn_eq N σ code hpos act hn hd
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj0 : j = 0 := by simp [Expr.arity] at hj; omega
        subst hj0
        simp only [Nat.add_zero] at hg ⊢
        simp only [fillCodeAt, hg, fillToks, List.cons_append, List.getD_cons_zero, ha, fillVal, fillLift]
        simp [Expr.encode, fillL, Expr.top]
      · rw [show Expr.arity (Expr.coupon (S := S) k) = 1 from rfl, foldl_take_succ _ _
          (by rw [fillToks2_length]; exact hlen), hs, fillToks2_getElem]
        have h0 : toks[m] = (NTok.coupon k, pres 0) := by
          have := hg; simp only [Nat.add_zero, List.getD_eq_getElem _ _ hlen] at this
          simpa [fillToks] using this
        simp [h0, fillS2, finStackStep, fillStep2, pushOf]
  | pres, _, _, .id w, hn, m, post, hd, ρ, S', hs => by
      have hlen : m < toks.length := by
        have := congrArg List.length hd; simp [fillToks] at this; omega
      have hg := getD_of_drop hd 0 (fillTokDflt N)
      have ha := fillAnn_eq N σ code hpos act hn hd
      have hw : w.length ≤ N := hn
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj0 : j = 0 := by simp [Expr.arity] at hj; omega
        subst hj0
        simp only [Nat.add_zero] at hg ⊢
        simp only [fillCodeAt, hg, fillToks, List.cons_append, List.getD_cons_zero, idTok, hw, dite_true, ha,
          fillVal, fillLift]
        simp [Expr.encode, fillL, Expr.top]
      · rw [show Expr.arity (Expr.id (S := S) w) = 1 from rfl, foldl_take_succ _ _
          (by rw [fillToks2_length]; exact hlen), hs, fillToks2_getElem]
        have h0 : toks[m] = (idTok (S₀ := S) N w, pres 0) := by
          have := hg; simp only [Nat.add_zero, List.getD_eq_getElem _ _ hlen] at this
          simpa [fillToks] using this
        simp [h0, idTok, hw, fillS2, finStackStep, fillStep2, pushOf]
  | pres, _, _, .read a, hn, m, post, hd, ρ, S', hs => by
      have hlen : m + 1 < toks.length := by
        have := congrArg List.length hd; simp [fillToks] at this; omega
      have hg0 := getD_of_drop hd 0 (fillTokDflt N)
      have hg1 := getD_of_drop hd 1 (fillTokDflt N)
      have ha := fillAnn_eq N σ code hpos act hn hd
      have h0 : toks[m] = (NTok.read a, pres 0) := by
        have := hg0; simp only [Nat.add_zero, List.getD_eq_getElem _ _ (by omega : m < toks.length)] at this
        simpa [fillToks] using this
      have h1 : toks[m + 1] = (NTok.rslot, pres 1) := by
        have := hg1; simp only [List.getD_eq_getElem _ _ hlen] at this
        simpa [fillToks] using this
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj1 : j = 0 ∨ j = 1 := by simp [Expr.arity] at hj; omega
        rcases hj1 with rfl | rfl
        · simp only [Nat.add_zero] at hg0 ⊢
          simp only [fillCodeAt, hg0, fillToks, List.cons_append, List.getD_cons_zero, ha, fillVal, fillLift]
          simp [Expr.encode, fillL, Expr.top]
        · have e1 : toks.getD (m + 1) (fillTokDflt N) = (NTok.rslot, pres 1) := by rw [hg1]; simp [fillToks]
          have e0 : toks.getD (m + 1 - 1) (fillTokDflt N) = (NTok.read a, pres 0) := by
            rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega), h0]
          simp only [fillCodeAt, e1, e0]
          simp [Expr.encode, fillL]
      · rw [show Expr.arity (Expr.read (S := S) a) = 1 + 1 from rfl, ← Nat.add_assoc,
          foldl_take_succ _ _ (by rw [fillToks2_length]; exact hlen),
          foldl_take_succ _ _ (by rw [fillToks2_length]; omega), hs, fillToks2_getElem, fillToks2_getElem]
        simp [h0, h1, fillS2, finStackStep, fillStep2, pushOf]
  | pres, _, _, .comp f g, hn, m, post, hd, ρ, S', hs => by
      have hlen : m < toks.length := by
        have := congrArg List.length hd; simp [fillToks] at this; omega
      have hg0 := getD_of_drop hd 0 (fillTokDflt N)
      have ha := fillAnn_eq N σ code hpos act hn hd
      have h0 : toks[m] = (NTok.comp, pres 0) := by
        have := hg0; simp only [Nat.add_zero, List.getD_eq_getElem _ _ hlen] at this
        simpa [fillToks] using this
      have hs1 : ((fillToks2 N σ code act toks).take (m + 1)).foldl (fillS2 S N) [ρ₀] = ρ :: ρ :: S' := by
        rw [foldl_take_succ _ _ (by rw [fillToks2_length]; exact hlen), hs, fillToks2_getElem]
        simp [h0, fillS2, finStackStep, fillStep2, pushOf]
      have hdf : toks.drop (m + 1) = fillToks N (fun i => pres (i + 1)) f ++
          (fillToks N (fun i => pres (i + (1 + Expr.arity f))) g ++ post) := by
        rw [← List.drop_drop, hd]; simp [fillToks]
      obtain ⟨If, Sf⟩ := fillCodes_ctx ρ₀ toks _ f hn.2.2.1 (m + 1) _ hdf ρ (ρ :: S') hs1
      have hdg : toks.drop (m + 1 + Expr.arity f) = fillToks N (fun i => pres (i + (1 + Expr.arity f))) g ++ post := by
        rw [← List.drop_drop, hdf]; exact List.drop_left' (fillToks_length N _ f)
      obtain ⟨Ig, Sg⟩ := fillCodes_ctx ρ₀ toks _ g hn.2.2.2 (m + 1 + Expr.arity f) _ hdg ρ S' Sf
      refine ⟨fun j hj => ?_, ?_⟩
      · simp only [Expr.encode, fillL]
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp only [Nat.add_zero] at hg0 ⊢
          have hl : fillLift N σ code act toks ρ₀ m = ρ := by unfold fillLift; rw [hs]; rfl
          simp only [fillCodeAt, hg0, fillToks, List.cons_append, List.getD_cons_zero, ha, fillVal, hl]
          simp [fillL, Expr.top]
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [List.getD_cons_succ]
          by_cases hjf : j' < Expr.arity f
          · rw [List.getD_append _ _ _ _ (by rw [Expr.length_encode]; exact hjf), ← If j' hjf]
            congr 1; omega
          · have hjg : j' - Expr.arity f < Expr.arity g := by simp [Expr.arity] at hj; omega
            rw [List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega), Expr.length_encode,
              ← Ig _ hjg]
            congr 1; omega
      · rw [show m + Expr.arity (Expr.comp f g) = m + 1 + Expr.arity f + Expr.arity g by
          simp [Expr.arity]; omega]
        exact Sg
  | pres, _, _, .tensor (v' := v') f g, hn, m, post, hd, ρ, S', hs => by
      have hlen : m < toks.length := by
        have := congrArg List.length hd; simp [fillToks] at this; omega
      have hg0 := getD_of_drop hd 0 (fillTokDflt N)
      have ha := fillAnn_eq N σ code hpos act hn hd
      have h0 : toks[m] = (NTok.tensor, pres 0) := by
        have := hg0; simp only [Nat.add_zero, List.getD_eq_getElem _ _ hlen] at this
        simpa [fillToks] using this
      have hs1 : ((fillToks2 N σ code act toks).take (m + 1)).foldl (fillS2 S N) [ρ₀] =
          leftLift σ v' ρ :: ρ :: S' := by
        rw [foldl_take_succ _ _ (by rw [fillToks2_length]; exact hlen), hs, fillToks2_getElem, ha]
        simp [h0, fillS2, finStackStep, fillStep2, pushOf, fillVal, fillRightP, leftLift]
      have hdf : toks.drop (m + 1) = fillToks N (fun i => pres (i + 1)) f ++
          (fillToks N (fun i => pres (i + (1 + Expr.arity f))) g ++ post) := by
        rw [← List.drop_drop, hd]; simp [fillToks]
      obtain ⟨If, Sf⟩ := fillCodes_ctx ρ₀ toks _ f hn.2.2.1 (m + 1) _ hdf (leftLift σ v' ρ) (ρ :: S') hs1
      have hdg : toks.drop (m + 1 + Expr.arity f) = fillToks N (fun i => pres (i + (1 + Expr.arity f))) g ++ post := by
        rw [← List.drop_drop, hdf]; exact List.drop_left' (fillToks_length N _ f)
      obtain ⟨Ig, Sg⟩ := fillCodes_ctx ρ₀ toks _ g hn.2.2.2 (m + 1 + Expr.arity f) _ hdg ρ S' Sf
      refine ⟨fun j hj => ?_, ?_⟩
      · simp only [Expr.encode, fillL]
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp only [Nat.add_zero] at hg0 ⊢
          have hl : fillLift N σ code act toks ρ₀ m = ρ := by unfold fillLift; rw [hs]; rfl
          simp only [fillCodeAt, hg0, fillToks, List.cons_append, List.getD_cons_zero, ha, fillVal, hl]
          simp [fillL, Expr.top]
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [List.getD_cons_succ]
          by_cases hjf : j' < Expr.arity f
          · rw [List.getD_append _ _ _ _ (by rw [Expr.length_encode]; exact hjf), ← If j' hjf]
            congr 1; omega
          · have hjg : j' - Expr.arity f < Expr.arity g := by simp [Expr.arity] at hj; omega
            rw [List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega), Expr.length_encode,
              ← Ig _ hjg]
            congr 1; omega
      · rw [show m + Expr.arity (Expr.tensor f g) = m + 1 + Expr.arity f + Expr.arity g by
          simp [Expr.arity]; omega]
        exact Sg

omit [Fintype H] in
/-- **The code of the completion of prescribed labels is read off the nodes with their prescriptions**, for an
expression whose identities are short. -/
theorem fillCodes_eq (pres : ℕ → Option (Fin d)) {u v : List (Fin n)} (e : Expr S u v) (hn : Narrow N e) (ρ₀ : H) :
    fillCodes N σ code hpos act hr (fillToks N pres e) ρ₀ = Expr.encode code hr e (fillL σ code hpos act pres ρ₀ e) := by
  have h := (fillCodes_ctx N σ code hpos act hr ρ₀ (fillToks N pres e) pres e hn 0 [] (by simp) ρ₀ [] (by simp)).1
  apply List.ext_getElem (by simp [fillCodes, fillToks_length, Expr.length_encode])
  intro k h1 h2
  simp only [fillCodes, List.getElem_map, List.getElem_range]
  have hk : k < Expr.arity e := by simpa [fillCodes, fillToks_length] using h1
  have hk' := h k hk
  rw [Nat.zero_add] at hk'
  rw [hk', List.getD_eq_getElem _ _ h2]

end SymPlGH.Paper.Section14Record
