module

public import SymPlGH.Paper.Section14RecordInterface
public import SymPlGH.Decision.Even.Exist.WholeLetters
public import SymPlGH.Even.Direct.Compile.CompileWords

/-!
# The values of the nodes read on the expansion (Section 14.10, 'The expansion of the closed diagram')

A wire type `c` of the kit is a string `wk c` of letters of the datum, an index of it being the flat index of an
assignment of its string (`wholeDim`, `wholeIdx`); a string of wire types expands into a string of letters of the
datum (`expandW`) and an index of it into an assignment of the expansion (`expandI`). A value of a node is **read
as** a function `G` of index lists of the expansion with the scalar `s` (`NVal.ReadsAs`) when its entries at indices
of its strings are `s` times the image of `G` at the expanded indices.

The operations of the values agree with those of the functions on the expansion: a tensor product splits the index
lists (`readsAs_tensor`), a composition sums over the assignments of the middle string (`readsAs_comp`), the identity
compares the index lists (`readsAs_idOn`), and the cup and the pairing of a string are the genuine ones of its
expansion (`readsAs_cupOf`, `readsAs_capOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

/-! ## Expansion of strings of wire types -/

section Expand

variable {dimE : ℕ → ℕ} {wk : ℕ → Word}

theorem expandW_app (u v : Word) : expandW wk (u ++ v) = expandW wk u ++ expandW wk v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [expandW, ih]

theorem expandI_app : ∀ (u v : Word) (A B : List ℕ), A.length = u.length →
    expandI dimE wk (u ++ v) (A ++ B) = expandI dimE wk u A ++ expandI dimE wk v B
  | [], v, [], B, _ => by simp [expandI]
  | a :: u, v, i :: A, B, h => by
      simp only [List.cons_append, expandI]
      rw [expandI_app u v A B (by simpa using h), List.append_assoc]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem wholeWord_flip' (a : Letter) : wholeWord wk (a.1, !a.2) = WordNode.dualWord (wholeWord wk a) := by
  obtain ⟨x, _ | _⟩ := a <;> simp [wholeWord, dualWord_dualWord]

theorem wholeIdx_flip' (a : Letter) (i : ℕ) : wholeIdx dimE wk (a.1, !a.2) i = (wholeIdx dimE wk a i).reverse := by
  obtain ⟨x, _ | _⟩ := a <;> simp [wholeIdx]

theorem expandW_dual : ∀ C : Word, expandW wk (WordNode.dualWord C) = WordNode.dualWord (expandW wk C)
  | [] => rfl
  | a :: C => by
      rw [dualWord_cons, expandW_app, expandW_dual C]
      simp [expandW, wholeWord_flip']

theorem expandI_dual : ∀ (C : Word) (A : List ℕ), A.length = C.length →
    expandI dimE wk (WordNode.dualWord C) A.reverse = (expandI dimE wk C A).reverse
  | [], [], _ => rfl
  | a :: C, i :: A, h => by
      have hl : A.reverse.length = (WordNode.dualWord C).length := by
        simp only [List.length_reverse, length_dualWord]; simpa using h
      rw [dualWord_cons, List.reverse_cons, expandI_app _ _ _ _ hl, expandI_dual C A (by simpa using h)]
      simp [expandI, wholeIdx_flip']
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem expandI_inj : ∀ {C : Word} {A A' : List ℕ}, Valid (wholeDim dimE wk) C A →
    Valid (wholeDim dimE wk) C A' → expandI dimE wk C A = expandI dimE wk C A' → A = A'
  | [], [], [], _, _, _ => rfl
  | a :: C, i :: A, i' :: A', .cons hi hA, .cons hi' hA', e => by
      simp only [expandI] at e
      obtain ⟨e₁, e₂⟩ := List.append_inj e ((length_wholeIdx a i).trans (length_wholeIdx a i').symm)
      have hii : i = i' := by
        obtain ⟨x, _ | _⟩ := a
        · simp only [wholeIdx, Bool.false_eq_true, ↓reduceIte] at e₁
          exact unflat_inj hi hi' e₁
        · simp only [wholeIdx, ↓reduceIte] at e₁
          exact unflat_inj hi hi' (List.reverse_injective e₁)
      rw [hii, expandI_inj hA hA' e₂]

theorem length_expandI_v {C : Word} {A : List ℕ} (h : Valid (wholeDim dimE wk) C A) :
    (expandI dimE wk C A).length = (expandW wk C).length :=
  length_expandI C A (valid_length h)

theorem expandI_app_v {u v : Word} {A : List ℕ} (h : Valid (wholeDim dimE wk) (u ++ v) A) :
    expandI dimE wk (u ++ v) A = expandI dimE wk u (A.take u.length) ++ expandI dimE wk v (A.drop u.length) := by
  conv_lhs => rw [← List.take_append_drop u.length A]
  exact expandI_app u v _ _ (valid_length h.take_append)

theorem expandI_nil (A : List ℕ) : expandI dimE wk [] A = [] := by
  cases A <;> rfl

theorem valid_nil_iff {d : ℕ → ℕ} {A : List ℕ} : Valid d [] A ↔ A = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact List.Forall₂.nil

end Expand

/-! ## Sums -/

section Sums

theorem map_sumOver {L : Type} [CommRing L] (ι : L →+* ℂ) (d : ℕ → ℕ) :
    ∀ (W : Word) (f : List ℕ → L), ι (sumOver d W f) = sumOver d W fun l => ι (f l)
  | [], f => rfl
  | a :: W, f => by
      simp only [sumOver, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_sumOver ι d W _

theorem sumOver_zero_v {K : Type} [CommRing K] (d : ℕ → ℕ) :
    ∀ W : Word, sumOver d W (fun _ => (0 : K)) = 0
  | [] => rfl
  | a :: W => by simp [sumOver, sumOver_zero_v d W]

theorem sumOver_delta_l {K : Type} [CommRing K] (d : ℕ → ℕ) :
    ∀ (W : Word) (y : List ℕ), Valid d W y → ∀ f : List ℕ → K,
      sumOver d W (fun m => (if y = m then 1 else 0) * f m) = f y
  | [], y, v, f => by cases v; simp [sumOver]
  | a :: W, y₀, v, f => by
      obtain ⟨j, y, rfl⟩ : ∃ j r, y₀ = j :: r := by
        cases v with
        | cons _ _ => exact ⟨_, _, rfl⟩
      obtain ⟨hj, hy⟩ := List.forall₂_cons.mp v
      simp only [sumOver]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · have := sumOver_delta_l d W y hy fun m => f (j :: m)
        refine Eq.trans (sumOver_congr d W fun m _ => ?_) this
        by_cases e : y = m
        · subst e; simp
        · have e' : ¬ j :: y = j :: m := fun h => e (List.cons.inj h).2
          simp [e, e']
      · intro b _ hb
        have : ∀ m : List ℕ, (if j :: y = b.val :: m then (1 : K) else 0) = 0 := by
          intro m
          rw [if_neg]
          intro e
          exact hb (Fin.ext (List.cons.inj e).1.symm)
        simp only [this, zero_mul]
        exact sumOver_zero_v d W
      · simp

theorem sumOver_delta_r {K : Type} [CommRing K] (d : ℕ → ℕ) (W : Word) (y : List ℕ) (v : Valid d W y)
    (f : List ℕ → K) : sumOver d W (fun m => f m * (if m = y then 1 else 0)) = f y := by
  rw [← sumOver_delta_l d W y v f]
  refine sumOver_congr d W fun m _ => ?_
  by_cases e : m = y
  · subst e; simp
  · have e' : ¬ y = m := fun h => e h.symm
    simp [e, e']

end Sums

/-! ## Values of nodes -/

namespace NVal

/-- The identity on a string. -/
def idOn (U : Word) : NVal := ⟨U, U, fun o i => if o = i then 1 else 0⟩

/-- The pairing of a string with its dual: `W^∨ W → []`. -/
def capOf (W : Word) : NVal :=
  ⟨WordNode.dualWord W ++ W, [], fun o i => if o = [] ∧ i.drop W.length = (i.take W.length).reverse then 1 else 0⟩

/-- **Two values agree on the indices of their strings**: the same strings, and the same entries at the indices. -/
def EqOn (d : ℕ → ℕ) (V V' : NVal) : Prop :=
  V.src = V'.src ∧ V.tgt = V'.tgt ∧ ∀ o i, Valid d V.tgt o → Valid d V.src i → V.f o i = V'.f o i

end NVal

variable {L : Type} [CommRing L] (ι : L →+* ℂ) (dimE : ℕ → ℕ) (wk : ℕ → Word)

/-- **A value read on the expansion**: at indices of its strings, the entry of the value is `s` times the image of `G`
at the expanded indices. -/
def NVal.ReadsAs (V : NVal) (s : ℂ) (G : List ℕ → List ℕ → L) : Prop :=
  ∀ o i, Valid (wholeDim dimE wk) V.tgt o → Valid (wholeDim dimE wk) V.src i →
    V.f o i = s * ι (G (expandI dimE wk V.tgt o) (expandI dimE wk V.src i))

variable {ι dimE wk}

theorem NVal.ReadsAs.of_eqOn {V V' : NVal} {s : ℂ} {G : List ℕ → List ℕ → L} (h : V'.ReadsAs ι dimE wk s G)
    (e : NVal.EqOn (wholeDim dimE wk) V V') : V.ReadsAs ι dimE wk s G := by
  obtain ⟨es, et, ef⟩ := e
  intro o i ho hi
  rw [ef o i ho hi, h o i (et ▸ ho) (es ▸ hi), es, et]

theorem NVal.ReadsAs.congr {V : NVal} {s s' : ℂ} {G G' : List ℕ → List ℕ → L} (h : V.ReadsAs ι dimE wk s G)
    (hs : s = s')
    (same : ∀ o i, Valid (wholeDim dimE wk) V.tgt o → Valid (wholeDim dimE wk) V.src i →
      G (expandI dimE wk V.tgt o) (expandI dimE wk V.src i) = G' (expandI dimE wk V.tgt o) (expandI dimE wk V.src i)) :
    V.ReadsAs ι dimE wk s' G' := by
  intro o i ho hi
  rw [h o i ho hi, same o i ho hi, hs]

theorem readsAs_smul {V : NVal} {s : ℂ} {G : List ℕ → List ℕ → L} (c : ℂ) (h : V.ReadsAs ι dimE wk s G) :
    (NVal.smul c V).ReadsAs ι dimE wk (c * s) G := by
  intro o i ho hi
  show c * V.f o i = _
  rw [h o i ho hi, mul_assoc]
  rfl

theorem readsAs_tensor {x y : NVal} {sx sy : ℂ} {Gx Gy : List ℕ → List ℕ → L} (hx : x.ReadsAs ι dimE wk sx Gx)
    (hy : y.ReadsAs ι dimE wk sy Gy) :
    (x.tensor y).ReadsAs ι dimE wk (sx * sy) fun o i =>
      Gx (o.take (expandW wk x.tgt).length) (i.take (expandW wk x.src).length) *
        Gy (o.drop (expandW wk x.tgt).length) (i.drop (expandW wk x.src).length) := by
  intro o i ho hi
  change Valid _ (x.tgt ++ y.tgt) o at ho
  change Valid _ (x.src ++ y.src) i at hi
  dsimp only [NVal.tensor]
  rw [hx _ _ ho.take_append hi.take_append, hy _ _ ho.drop_append hi.drop_append, expandI_app_v ho,
    expandI_app_v hi]
  rw [List.take_left' (length_expandI_v ho.take_append), List.take_left' (length_expandI_v hi.take_append),
    List.drop_left' (length_expandI_v ho.take_append), List.drop_left' (length_expandI_v hi.take_append), map_mul]
  ring

theorem readsAs_comp {x y : NVal} {sx sy : ℂ} {Gx Gy : List ℕ → List ℕ → L} (hxy : x.tgt = y.src)
    (hx : x.ReadsAs ι dimE wk sx Gx) (hy : y.ReadsAs ι dimE wk sy Gy) :
    (NVal.comp (wholeDim dimE wk) x y).ReadsAs ι dimE wk (sx * sy) fun o i =>
      sumOver dimE (expandW wk x.tgt) fun m => Gy o m * Gx m i := by
  intro o i ho hi
  change Valid _ y.tgt o at ho
  change Valid _ x.src i at hi
  show (if x.tgt = y.src then sumOver (wholeDim dimE wk) x.tgt (fun m => y.f o m * x.f m i) else 0) =
    _ * ι (sumOver dimE (expandW wk x.tgt) fun m => Gy (expandI dimE wk y.tgt o) m * Gx m (expandI dimE wk x.src i))
  rw [ite_cond_eq_true _ _ (eq_true hxy), map_sumOver, ← sumOver_mul_left, ← sumOver_whole]
  refine sumOver_congr _ _ fun m hm => ?_
  rw [hy o m ho (hxy ▸ hm), hx m i hm hi, ← hxy, map_mul]
  ring

theorem readsAs_idOn (U : Word) :
    (NVal.idOn U).ReadsAs ι dimE wk 1 fun o i => if o = i then 1 else 0 := by
  intro o i ho hi
  show (if o = i then (1 : ℂ) else 0) = 1 * ι (if expandI dimE wk U o = expandI dimE wk U i then 1 else 0)
  by_cases e : o = i
  · subst e; simp
  · have e' : expandI dimE wk U o ≠ expandI dimE wk U i := fun h => e (expandI_inj ho hi h)
    simp [e, e']

theorem readsAs_cupOf (W : Word) :
    (NVal.cupOf W).ReadsAs ι dimE wk 1 (cupRep (expandW wk W).length) := by
  intro o i ho hi
  change Valid _ (W ++ WordNode.dualWord W) o at ho
  change Valid _ [] i at hi
  obtain rfl := valid_nil_iff.mp hi
  have hd : Valid (wholeDim dimE wk) W (o.drop W.length).reverse := by
    have := valid_dualWord_reverse ho.drop_append
    rwa [dualWord_dualWord] at this
  have hdl : (o.drop W.length).reverse.length = W.length := valid_length hd
  show (if [] = [] ∧ o.drop W.length = (o.take W.length).reverse then (1 : ℂ) else 0) =
    1 * ι (cupRep (expandW wk W).length (expandI dimE wk (W ++ WordNode.dualWord W) o) (expandI dimE wk [] []))
  rw [expandI_app_v ho, expandI_nil]
  have e1 : expandI dimE wk (WordNode.dualWord W) (o.drop W.length) =
      (expandI dimE wk W (o.drop W.length).reverse).reverse := by
    rw [← expandI_dual W _ hdl, List.reverse_reverse]
  rw [e1]
  unfold cupRep
  rw [List.take_left' (length_expandI_v ho.take_append), List.drop_left' (length_expandI_v ho.take_append)]
  have iff : o.drop W.length = (o.take W.length).reverse ↔
      (expandI dimE wk W (o.drop W.length).reverse).reverse = (expandI dimE wk W (o.take W.length)).reverse := by
    rw [List.reverse_inj]
    constructor
    · intro h; rw [h, List.reverse_reverse]
    · intro h
      have := expandI_inj hd ho.take_append h
      rw [← List.reverse_reverse (o.drop W.length), this]
  by_cases c : o.drop W.length = (o.take W.length).reverse
  · simp [c]
  · have c' := mt iff.mpr c
    simp [c, c']

theorem readsAs_capOf (W : Word) :
    (NVal.capOf W).ReadsAs ι dimE wk 1 (capRep (expandW wk W).length) := by
  intro o i ho hi
  change Valid _ [] o at ho
  change Valid _ (WordNode.dualWord W ++ W) i at hi
  obtain rfl := valid_nil_iff.mp ho
  have hW : (WordNode.dualWord W).length = W.length := length_dualWord W
  have hd : Valid (wholeDim dimE wk) W (i.take W.length).reverse := by
    have := valid_dualWord_reverse hi.take_append
    rwa [dualWord_dualWord, hW] at this
  have hdl : (i.take W.length).reverse.length = W.length := valid_length hd
  have hv2 : Valid (wholeDim dimE wk) W (i.drop W.length) := by
    have := hi.drop_append; rwa [hW] at this
  show (if [] = [] ∧ i.drop W.length = (i.take W.length).reverse then (1 : ℂ) else 0) =
    1 * ι (capRep (expandW wk W).length (expandI dimE wk [] []) (expandI dimE wk (WordNode.dualWord W ++ W) i))
  rw [expandI_app_v hi, expandI_nil, hW]
  have e1 : expandI dimE wk (WordNode.dualWord W) (i.take W.length) =
      (expandI dimE wk W (i.take W.length).reverse).reverse := by
    rw [← expandI_dual W _ hdl, List.reverse_reverse]
  rw [e1]
  unfold capRep
  have hlen : ((expandI dimE wk W (i.take W.length).reverse).reverse).length = (expandW wk W).length := by
    rw [List.length_reverse, length_expandI_v hd]
  rw [List.take_left' hlen, List.drop_left' hlen, List.reverse_reverse]
  have iff : i.drop W.length = (i.take W.length).reverse ↔
      expandI dimE wk W (i.drop W.length) = expandI dimE wk W (i.take W.length).reverse := by
    constructor
    · intro h; rw [h]
    · intro h; exact expandI_inj hv2 hd h
  by_cases c : i.drop W.length = (i.take W.length).reverse
  · simp [c]
  · have c' := mt iff.mpr c
    simp [c, c']

end SymPlGH.Paper.Section14Record
