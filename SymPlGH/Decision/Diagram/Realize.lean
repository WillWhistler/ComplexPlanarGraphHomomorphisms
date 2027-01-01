module

public import SymPlGH.Decision.Diagram.LitFlat
public import SymPlGH.Decision.Diagram.TwoMarkEffects

@[expose] public section

attribute [local simp] Function.swap

/-!
# Typed plane effects realized by literal expressions

Lemma 43.1 (each diagram is a finite expression in the listed maps) and
Section 43 (the parity palette of Section 17 on `A, X`, both sorts with their
coordinate cups and caps). Every sort `s` is a letter `lt s` of literal size `q = card Col`; a list
of sorts is the right nested word `wT lt ss`. The effects at the sorts `ss` realized as literal
expressions from `wT lt ss` to the empty word form typed plane effects (`realizedPlane`), when every
sort has a cup state `[a = b] · γ s a` with `|γ s a| = 1` and the admissible spiders are realized.
The edge weights of a sort are the matrices whose edge states are literal expressions.

Every construction is plane: juxtaposition and insertion go through the splitting of strand words
(`splitT`) and the tensor product with identities (`middle`), the cap of two adjacent positions
inserts an edge state, and the rotation of the boundary inserts the effect inside the cap of its
first sort and closes it with the cup.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Diagram

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces

variable {κ Λ Col σ : Type} [Fintype Col] [ColNum Col] [DecidableEq Col] [Nonempty Col]
  {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}

local notation "q" => Fintype.card Col

/-- The word of the sorts `ss`, one letter per position, right nested, closed by the empty
word. -/
def wT (lt : σ → Λ ⊕ κ) : List σ → Word (Λ ⊕ κ)
  | [] => .empty
  | s :: ss => .tensor (.letter (lt s)) (wT lt ss)

/-- If every sort realizes with `q` colours, the word of a sort list of length `n` has size `q^n`. -/
theorem wsize_wT {lt : σ → Λ ⊕ κ} (hlt : ∀ s, nL (lt s) = q) :
    ∀ ss, wsize nL (wT lt ss) = q ^ ss.length
  | [] => rfl
  | s :: ss => by simp only [wT, wsize, wsize_wT hlt ss, hlt, List.length_cons, pow_succ']

/-- The conjugate of the delta `deltaL z y` is `deltaL y z`. -/
theorem star_deltaL (z y : List Col) : star (deltaL z y) = deltaL y z := by
  simp only [deltaL, eq_comm (a := z)]; split_ifs <;> simp

/-- The list delta is symmetric. -/
theorem deltaL_comm (y x : List Col) : deltaL y x = deltaL x y := by
  simp only [deltaL, eq_comm (a := y)]

/-- The delta of two colour lists splits as the product of the deltas of their first `k` entries
    and of the rest. -/
theorem deltaL_split (k : ℕ) (y x : List Col) :
    deltaL (y.take k) (x.take k) * deltaL (y.drop k) (x.drop k) = deltaL y x := by
  simp only [deltaL]
  by_cases h : y = x
  · subst h; simp
  · have : ¬ (y.take k = x.take k ∧ y.drop k = x.drop k) := fun h' => h (by
      rw [← List.take_append_drop k y, ← List.take_append_drop k x, h'.1, h'.2])
    by_cases h1 : y.take k = x.take k
    · have h2 : y.drop k ≠ x.drop k := fun h2 => this ⟨h1, h2⟩
      simp [h, h1, h2]
    · simp [h, h1]

/-! ### Sums over colour lists -/

/-- Sums over colour lists of length `k` agree for summands that agree on such lists. -/
theorem lsum_congr {k : ℕ} {F G : List Col → ℂ} (h : ∀ z : List Col, z.length = k → F z = G z) :
    lsum k F = lsum k G :=
  Finset.sum_congr rfl fun _ _ => h _ (length_dec _ _)

/-- A constant factor goes into the list sum. -/
theorem mul_lsum (k : ℕ) (c : ℂ) (F : List Col → ℂ) : c * lsum k F = lsum k fun z => c * F z := by
  simp only [lsum, Finset.mul_sum]

/-- A sum over colour lists of length `a + b` is a double sum over lists of lengths `a` and `b`. -/
theorem lsum_add (a b : ℕ) (F : List Col → ℂ) :
    lsum (a + b) F = lsum a fun z₁ => lsum b fun z₂ => F (z₁ ++ z₂) := by
  induction a generalizing F with
  | zero => rw [Nat.zero_add, lsum_zero]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, lsum_succ, lsum_succ]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih]
    rfl

/-- A sum over colour lists of length `2` is the double sum over pairs of colours. -/
theorem lsum_two (F : List Col → ℂ) : lsum 2 F = ∑ a, ∑ b, F [a, b] := by
  rw [lsum_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lsum_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lsum_zero]

/-! ### Literal expressions with identity literal maps -/

namespace LitF

/-- The literal form is invariant under rewriting its lengths by equalities. -/
theorem cast {X Y : Word (Λ ⊕ κ)} {n m n' m' : ℕ} {T : List Col → List Col → ℂ}
    (h : LitF nL base X Y n m T) (hn : n = n') (hm : m = m') : LitF nL base X Y n' m' T := by
  subst hn hm; exact h

/-- The literal form is invariant under rewriting its words by equalities. -/
theorem castW {X Y X' Y' : Word (Λ ⊕ κ)} {n m : ℕ} {T : List Col → List Col → ℂ}
    (h : LitF nL base X Y n m T) (hX : X = X') (hY : Y = Y') : LitF nL base X' Y' n m T := by
  subst hX hY; exact h

/-- Composition with an identity literal map after. -/
theorem comp_deltaR {X Y Z : Word (Λ ⊕ κ)} {n m : ℕ} {T : List Col → List Col → ℂ}
    (h : LitF nL base X Y n m T) (hd : LitF nL base Y Z m m (deltaL (Col := Col))) : LitF nL base X Z n m T :=
  (h.comp hd).congr fun y x hy _ => lsum_delta_left y hy (fun z => T z x)

/-- Composition with an identity literal map before. -/
theorem deltaL_comp {X Y Z : Word (Λ ⊕ κ)} {n m : ℕ} {T : List Col → List Col → ℂ}
    (hd : LitF nL base X Y n n (deltaL (Col := Col))) (h : LitF nL base Y Z n m T) : LitF nL base X Z n m T :=
  (hd.comp h).congr fun y x _ hx => lsum_delta_right x hx (fun z => T y z)

/-- The adjoint of a literal delta table is a literal delta table. -/
theorem adjoint_delta {X Y : Word (Λ ⊕ κ)} {n m : ℕ}
    (h : LitF nL base X Y n m (deltaL (Col := Col))) : LitF nL base Y X m n (deltaL (Col := Col)) :=
  h.adjoint.congr fun y x _ _ => star_deltaL x y

end LitF

variable {lt : σ → Λ ⊕ κ}

/-- **Splitting a strand word** with the identity as literal map. -/
theorem splitT (hlt : ∀ s, nL (lt s) = q) :
    ∀ ss ss' : List σ, LitF nL base (wT lt (ss ++ ss')) (.tensor (wT lt ss) (wT lt ss'))
      (ss.length + ss'.length) (ss.length + ss'.length) (deltaL (Col := Col))
  | [], ss' => by
    have h := (LitF.lunitor (base := base) (Col := Col) (wsize_wT hlt ss')).adjoint
    have h' := h.congr (T' := deltaL) fun y x _ _ => star_deltaL x y
    show LitF nL base (wT lt ss') (.tensor .empty (wT lt ss')) (0 + ss'.length) (0 + ss'.length)
      deltaL
    exact h'.cast (Nat.zero_add _).symm rfl
  | s :: ss, ss' => by
    have ha : wsize nL (Word.letter (lt s)) = q ^ 1 := by simp [wsize, hlt]
    have h1 := LitF.tensor (LitF.id (base := base) (Col := Col) ha) (splitT hlt ss ss')
    have h1' := h1.congr (T' := deltaL) fun y x _ _ => deltaL_split 1 y x
    have h2 := LitF.adjoint_delta (LitF.assoc (base := base) (Col := Col) ha (wsize_wT hlt ss)
      (wsize_wT hlt ss'))
    have h := LitF.deltaL_comp h1' h2
    show LitF nL base (.tensor (.letter (lt s)) (wT lt (ss ++ ss')))
      (.tensor (.tensor (.letter (lt s)) (wT lt ss)) (wT lt ss'))
      ((s :: ss).length + ss'.length) ((s :: ss).length + ss'.length) deltaL
    exact h.cast (by simp; omega) (by simp; omega)

/-- The literal map of `id ⊗ F ⊗ id`: the identity on the first `i` and on the last positions,
`F` from `k` to `k'` positions in between. -/
def midT (i k k' : ℕ) (F : List Col → List Col → ℂ) (y x : List Col) : ℂ :=
  deltaL (y.take i) (x.take i) *
    (F ((y.drop i).take k') ((x.drop i).take k) * deltaL ((y.drop i).drop k') ((x.drop i).drop k))

/-- **A literal expression inside strands**: `F` between the sorts `ss` and `rs`. -/
theorem middle (hlt : ∀ s, nL (lt s) = q) (ss ms ms' rs : List σ) {F : List Col → List Col → ℂ}
    (hF : LitF nL base (wT lt ms) (wT lt ms') ms.length ms'.length F) :
    LitF nL base (wT lt (ss ++ (ms ++ rs))) (wT lt (ss ++ (ms' ++ rs)))
      (ss.length + (ms.length + rs.length)) (ss.length + (ms'.length + rs.length))
      (midT ss.length ms.length ms'.length F) := by
  have hS := wsize_wT (nL := nL) hlt ss
  have hR := wsize_wT (nL := nL) hlt rs
  have A := (splitT (base := base) (Col := Col) hlt ss (ms ++ rs)).cast
    (n' := ss.length + (ms.length + rs.length)) (m' := ss.length + (ms.length + rs.length))
    (by simp) (by simp)
  have B := (LitF.tensor (LitF.id (base := base) (Col := Col) hS)
    (splitT (base := base) (Col := Col) hlt ms rs)).congr (T' := deltaL)
    fun y x _ _ => deltaL_split ss.length y x
  have M := LitF.tensor (LitF.id (base := base) (Col := Col) hS) (LitF.tensor hF (LitF.id hR))
  have C := (LitF.tensor (LitF.id (base := base) (Col := Col) hS)
    (LitF.adjoint_delta (splitT (base := base) (Col := Col) hlt ms' rs))).congr (T' := deltaL)
    fun y x _ _ => deltaL_split ss.length y x
  have D := (LitF.adjoint_delta (splitT (base := base) (Col := Col) hlt ss (ms' ++ rs))).cast
    (n' := ss.length + (ms'.length + rs.length)) (m' := ss.length + (ms'.length + rs.length))
    (by simp) (by simp)
  exact A.deltaL_comp (B.deltaL_comp ((M.comp_deltaR C).comp_deltaR D))

/-- Summing an effect after `id ⊗ F ⊗ id` collapses the identities. -/
theorem lsum_midT (i k k' j : ℕ) (F : List Col → List Col → ℂ) (S : List Col → ℂ) (x : List Col)
    (hx : x.length = i + (k + j)) :
    lsum (i + (k' + j)) (fun z => S z * midT i k k' F z x) =
      lsum k' fun w => S (x.take i ++ (w ++ (x.drop i).drop k)) * F w ((x.drop i).take k) := by
  have hxi : (x.take i).length = i := by simp [hx]
  have hb : ((x.drop i).drop k).length = j := by simp [hx]; omega
  rw [lsum_add]
  calc lsum i (fun z₁ => lsum (k' + j) fun z₂ => S (z₁ ++ z₂) * midT i k k' F (z₁ ++ z₂) x)
      = lsum i (fun z₁ => deltaL (x.take i) z₁ * lsum (k' + j) fun r => S (z₁ ++ r) *
          (F (r.take k') ((x.drop i).take k) * deltaL (r.drop k') ((x.drop i).drop k))) := by
        refine lsum_congr fun z₁ hz₁ => ?_
        rw [mul_lsum]
        refine lsum_congr fun r _ => ?_
        simp only [midT, List.take_left' hz₁, List.drop_left' hz₁, deltaL_comm z₁]
        ring
    _ = lsum (k' + j) fun r => S (x.take i ++ r) *
          (F (r.take k') ((x.drop i).take k) * deltaL (r.drop k') ((x.drop i).drop k)) :=
        lsum_delta_left (x.take i) hxi _
    _ = _ := by
        rw [lsum_add]
        refine lsum_congr fun w hw => ?_
        calc lsum j (fun z₃ => S (x.take i ++ (w ++ z₃)) *
              (F ((w ++ z₃).take k') ((x.drop i).take k) *
                deltaL ((w ++ z₃).drop k') ((x.drop i).drop k)))
            = lsum j (fun z₃ => S (x.take i ++ (w ++ z₃)) * F w ((x.drop i).take k) *
                deltaL z₃ ((x.drop i).drop k)) := by
              refine lsum_congr fun z₃ _ => ?_
              rw [List.take_left' hw, List.drop_left' hw]
              ring
          _ = _ := lsum_delta_right _ hb _


variable (nL base lt) in
/-- The effects at the sorts `ss` realized by literal expressions from `wT lt ss` to the empty
word. -/
def RealizedMem (ss : List σ) (t : List Col → ℂ) : Prop :=
  LitF nL base (wT lt ss) .empty ss.length 0 fun _ x => t x

/-- **Insertion of a realized effect** into the boundary of another, at position `i`. -/
theorem realized_insert (hlt : ∀ s, nL (lt s) = q) (ss ss' : List σ) {t s : List Col → ℂ}
    (i : ℕ) (hi : i ≤ ss.length) (ht : RealizedMem nL base lt ss t)
    (hs : RealizedMem nL base lt ss' s) :
    RealizedMem nL base lt (ss.take i ++ ss' ++ ss.drop i) fun l =>
      t (l.take i ++ l.drop (i + ss'.length)) * s ((l.drop i).take ss'.length) := by
  have hpre : (ss.take i).length = i := by simp; omega
  have M := middle (base := base) (Col := Col) hlt (ss.take i) ss' [] (ss.drop i) hs
  have ht' : LitF nL base (wT lt (ss.take i ++ ([] ++ ss.drop i))) .empty
      ((ss.take i).length + (([] : List σ).length + (ss.drop i).length)) 0 fun _ x => t x :=
    LitF.cast (LitF.castW ht (by rw [List.nil_append, List.take_append_drop]) rfl)
      (by simp; omega) rfl
  have h := M.comp ht'
  have h2 : LitF nL base (wT lt (ss.take i ++ ss' ++ ss.drop i)) .empty
      (ss.take i ++ ss' ++ ss.drop i).length 0 _ :=
    LitF.cast (LitF.castW h (by rw [List.append_assoc]) rfl) (by simp) rfl
  refine h2.congr fun y x _ hx => ?_
  have hx' : x.length = (ss.take i).length + (ss'.length + (ss.drop i).length) := by
    rw [hx]; simp
  beta_reduce
  rw [lsum_midT _ _ _ _ _ _ x hx', show ([] : List σ).length = 0 from rfl, lsum_zero, hpre]
  simp [List.drop_drop]

/-- **Insertion of a realized state** into the boundary of a realized effect. -/
theorem realized_state (hlt : ∀ s, nL (lt s) = q) (pre ms post : List σ) {F : List Col → ℂ}
    (hF : LitF nL base .empty (wT lt ms) 0 ms.length fun y _ => F y) {t : List Col → ℂ}
    (ht : RealizedMem nL base lt (pre ++ (ms ++ post)) t) :
    RealizedMem nL base lt (pre ++ post) fun l =>
      lsum ms.length fun w => t (l.take pre.length ++ (w ++ l.drop pre.length)) * F w := by
  have M := middle (base := base) (Col := Col) hlt pre [] ms post hF
  have ht' : LitF nL base (wT lt (pre ++ (ms ++ post))) .empty
      (pre.length + (ms.length + post.length)) 0 fun _ x => t x := LitF.cast ht (by simp) rfl
  have h := M.comp ht'
  have h2 : LitF nL base (wT lt (pre ++ post)) .empty (pre ++ post).length 0 _ :=
    LitF.cast h (by simp) rfl
  refine h2.congr fun y x _ hx => ?_
  rw [lsum_midT _ _ _ _ _ _ x (by rw [hx]; simp)]
  simp

/-- The pair value of a matrix on two colours. -/
def pairM (ω : Matrix Col Col ℂ) : List Col → ℂ
  | [a, b] => ω a b
  | _ => 0

variable (nL base lt) in
/-- The edge weights on the sorts `s, s′`: the matrices whose edge states on `[s, s′]` are literal
expressions. -/
def edgeWs (s s' : σ) : Set (Matrix Col Col ℂ) :=
  {ω | LitF nL base .empty (wT lt [s, s']) 0 2 fun y _ => pairM ω y}

/-- The flat matrix of the zero kernel is zero. -/
theorem flat_zero (m n : ℕ) : flat (C := Col) m n (fun _ _ => 0) = 0 := by
  funext i j; simp [flat]

/-- The zero literal expression. -/
theorem LitF.zero' (hlt : ∀ s, nL (lt s) = q) (ss : List σ) :
    LitF nL base (wT lt ss) .empty ss.length 0 fun _ (_ : List Col) => (0 : ℂ) := by
  refine ⟨wsize_wT hlt ss, by simp [wsize], ?_⟩
  rw [flat_zero]
  exact LitGen.zero _ _

/-- **The cap of two adjacent positions** with an edge weight. -/
theorem realized_cap (hlt : ∀ s, nL (lt s) = q) (ss : List σ) (t : List Col → ℂ) (s s' : σ)
    (ω : Matrix Col Col ℂ) (hω : ω ∈ edgeWs nL base lt s s') (i : ℕ) (hi : i ≤ ss.length)
    (ht : RealizedMem nL base lt (ss.take i ++ s :: s' :: ss.drop i) t) :
    RealizedMem nL base lt ss fun l => ∑ a, ∑ b, ω a b * t (l.take i ++ a :: b :: l.drop i) := by
  have hpre : (ss.take i).length = i := by simp; omega
  have h := realized_state (base := base) hlt (ss.take i) [s, s'] (ss.drop i) hω ht
  rw [List.take_append_drop] at h
  refine h.congr fun y x _ _ => ?_
  beta_reduce
  rw [show ([s, s'] : List σ).length = 2 from rfl, lsum_two, hpre]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [pairM, List.cons_append, List.nil_append]
  ring

/-- The conjugate of a pair table is the pair table of the conjugate weights. -/
theorem star_pairD (v : Col → ℂ) (x : List Col) : star (pairD v x) = pairD (fun c => star (v c)) x := by
  match x with
  | [a, b] => simp only [pairD]; split_ifs <;> simp
  | [] => simp [pairD]
  | [_] => simp [pairD]
  | _ :: _ :: _ :: _ => simp [pairD]

/-- **Rotation of the boundary**, by the cup of the first sort around the effect. -/
theorem realized_rot (hlt : ∀ s, nL (lt s) = q) (dl : σ → σ) (hdl : ∀ s, dl (dl s) = s)
    (γ : σ → Col → ℂ) (hγ : ∀ s c, γ s c * star (γ s c) = 1)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, dl s]) 0 2 fun y _ => pairD (γ s) y)
    (s : σ) (ss : List σ) (t : List Col → ℂ) (ht : RealizedMem nL base lt (s :: ss) t) :
    RealizedMem nL base lt (ss ++ [s]) fun l => t (l.rotate ss.length) := by
  have hc2 : LitF nL base .empty (wT lt [dl s, s]) 0 2 fun y _ => pairD (γ (dl s)) y := by
    have := hcup (dl s); rwa [hdl] at this
  have hcap : RealizedMem nL base lt [dl s, s] fun x => pairD (fun c => star (γ (dl s) c)) x :=
    (LitF.adjoint hc2).congr fun y x _ _ => star_pairD _ x
  have hr := realized_insert (base := base) hlt [dl s, s] (s :: ss) 1 (by simp) hcap ht
  have hr' : RealizedMem nL base lt ([] ++ ([dl s, s] ++ (ss ++ [s]))) _ :=
    hr.castW (by simp) rfl |>.cast (by simp) rfl
  have h := realized_state (base := base) hlt [] [dl s, s] (ss ++ [s]) hc2 hr'
  refine h.congr fun y l _ hl => ?_
  rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
  · simp at hl
  · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
      List.length_nil] at hl ⊢
    have hL : L.length = ss.length := by omega
    rw [show ([dl s, s] : List σ).length = 2 from rfl, lsum_two, ← hL, List.rotate_append_length_eq]
    simp only [List.take_zero, List.drop_zero, List.nil_append, List.length_cons,
      List.cons_append, List.take_succ_cons, List.drop_succ_cons]
    have e1 : ∀ x x₁ : Col, List.drop (1 + (ss.length + 1)) (x :: x₁ :: (L ++ [b])) = [b] := by
      intro x x₁; rw [show 1 + (ss.length + 1) = L.length + 2 by omega]; simp
    have e2 : List.take ss.length (L ++ [b]) = L := by rw [← hL]; simp
    simp only [e1, e2, pairD]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b]
      · simp only [ite_true]
        linear_combination t (b :: L) * hγ (dl s) b
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · intro x _ hx
      exact Finset.sum_eq_zero fun x₁ _ => by simp [hx]
    · simp

/-- **Realized typed plane effects**: the effects realized by literal expressions, for the edge
weights whose edge states are literal expressions and the admissible spiders `Adm`, given the cup
`[a = b] · γ s a` of every sort with `|γ s a| = 1`. -/
def realizedPlane (hlt : ∀ s, nL (lt s) = q) (dl : σ → σ) (hdl : ∀ s, dl (dl s) = s)
    (γ : σ → Col → ℂ) (hγ : ∀ s c, γ s c * star (γ s c) = 1)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, dl s]) 0 2 fun y _ => pairD (γ s) y)
    (Adm : List σ → (Col → ℂ) → Prop)
    (hsp : ∀ ss u, Adm ss u → RealizedMem nL base lt ss (spiderEff u)) :
    UPlaneEffects σ Col ℂ (edgeWs nL base lt) Adm where
  mem := RealizedMem nL base lt
  ext ss t t' h hT := LitF.congr h fun _ x _ hx => hT x ((colList_univ _ _).mpr hx)
  zero ss := LitF.zero' hlt ss
  unit := by
    have h := LitF.id (nL := nL) (base := base) (Col := Col) (X := .empty) (n := 0) rfl
    refine h.congr fun y x hy hx => ?_
    rw [List.length_eq_zero_iff.mp hy, List.length_eq_zero_iff.mp hx]
    simp [deltaL]
  insert ss ss' t s i hi ht hs := realized_insert hlt ss ss' i hi ht hs
  rot s ss t h := realized_rot hlt dl hdl γ hγ hcup s ss t h
  cap ss t s s' ω hω i hi h := realized_cap hlt ss t s s' ω hω i hi h
  spider := hsp

/-! ### Spiders from the products and the weights -/

/-- The sort of a merged list of sorts: `op` folded from the right, the last sort itself for one
sort, `e` for the empty list (in the parity palette `op` is the sum of parities and `e` is the sort
`A`; on a shore of a bipartite datum `op` adds charges on that shore). -/
def foldS (op : σ → σ → σ) (e : σ) : List σ → σ
  | [] => e
  | [s] => s
  | s :: s' :: ss => op s (foldS op e (s' :: ss))

/-- The scalar factor of merging the sorts `ss` by products with factors `m r s`, merged from the
right. -/
def treeFac (op : σ → σ → σ) (e : σ) (m : σ → σ → Col → ℂ) : List σ → Col → ℂ
  | [] => fun _ => 1
  | [_] => fun _ => 1
  | s :: s' :: ss => fun c => m s (foldS op e (s' :: ss)) c * treeFac op e m (s' :: ss) c

/-- The literal map of the product `[a = c ∧ b = c] · f c`. -/
def prodT (f : Col → ℂ) : List Col → List Col → ℂ
  | [c], [a, b] => if a = c ∧ b = c then f c else 0
  | _, _ => 0

/-- The literal map of a one-strand state or effect `u`. -/
def single (u : Col → ℂ) : List Col → ℂ
  | [c] => u c
  | _ => 0

/-- The literal map of the merging tree: all colours equal to the output colour, times the factor
of the tree. -/
def treeT (op : σ → σ → σ) (e : σ) (m : σ → σ → Col → ℂ) (ss : List σ) (y x : List Col) : ℂ :=
  match y with
  | [c] => (x.map fun a => if a = c then (1 : ℂ) else 0).prod * treeFac op e m ss c
  | _ => 0

/-- **The merging tree** of the products, from the strands `ss` to one strand of the merged
sort. -/
theorem realized_tree (hlt : ∀ s, nL (lt s) = q) (op : σ → σ → σ) (e : σ) (m : σ → σ → Col → ℂ)
    (hη : LitF nL base .empty (wT lt [e]) 0 1 fun y _ => single (fun _ : Col => (1 : ℂ)) y)
    (hμ : ∀ r s, LitF nL base (wT lt [r, s]) (wT lt [op r s]) 2 1 (prodT (m r s))) :
    ∀ ss : List σ, LitF nL base (wT lt ss) (wT lt [foldS op e ss]) ss.length 1 (treeT op e m ss)
  | [] => hη.congr fun y x hy hx => by
      match y, hy, x, hx with
      | [c], _, [], _ => simp [single, treeT, treeFac]
  | [s] => by
    have ha : wsize nL (wT lt [s]) = q ^ 1 := wsize_wT hlt [s]
    refine (LitF.id (base := base) (Col := Col) ha).congr fun y x hy hx => ?_
    match y, hy, x, hx with
    | [c], _, [a], _ => by_cases h : c = a <;> simp [treeT, treeFac, deltaL, h, eq_comm (a := a)]
  | s :: s' :: ss => by
    have ha : wsize nL (Word.letter (lt s)) = q ^ 1 := by simp [wsize, hlt]
    have h1 := LitF.tensor (LitF.id (base := base) (Col := Col) ha)
      (realized_tree hlt op e m hη hμ (s' :: ss))
    have h := (h1.comp (hμ s (foldS op e (s' :: ss)))).cast (n' := (s :: s' :: ss).length)
      (by simp; omega) rfl
    refine h.congr fun y x hy hx => ?_
    match y, hy, x, hx with
    | [c], _, x₀ :: xs, hx =>
      simp only [List.length_cons] at hx
      rw [lsum_two]
      rw [Finset.sum_eq_single c, Finset.sum_eq_single c]
      · simp only [prodT, and_self, ite_true, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero, treeT, treeFac, deltaL, List.map_cons, List.prod_cons]
        by_cases h0 : c = x₀
        · subst h0; simp; ring
        · simp [h0, Ne.symm h0]
      · intro b _ hb; simp [prodT, hb]
      · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [prodT, ha]
      · simp

/-- **Realized spiders**: the merging tree followed by a weight effect `u` on the merged sort is the
spider with weight `u` times the factor of the tree. -/
theorem realized_spider (hlt : ∀ s, nL (lt s) = q) (op : σ → σ → σ) (e : σ)
    (m : σ → σ → Col → ℂ)
    (hη : LitF nL base .empty (wT lt [e]) 0 1 fun y _ => single (fun _ : Col => (1 : ℂ)) y)
    (hμ : ∀ r s, LitF nL base (wT lt [r, s]) (wT lt [op r s]) 2 1 (prodT (m r s)))
    (ss : List σ) {u : Col → ℂ}
    (hu : LitF nL base (wT lt [foldS op e ss]) .empty 1 0 fun _ x => single u x) :
    RealizedMem nL base lt ss (spiderEff fun c => u c * treeFac op e m ss c) := by
  have h := (realized_tree hlt op e m hη hμ ss).comp hu
  refine h.congr fun _ x _ _ => ?_
  rw [show (1 : ℕ) = 0 + 1 from rfl, lsum_succ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lsum_zero]
  simp only [single, treeT]
  ring

variable (nL base lt) in
/-- The spiders realized by merging trees: a leg list `ss` with the weight `v` is admissible when
`v = u · treeFac ss` for a weight effect `u` on the merged sort. -/
def TreeAdm (op : σ → σ → σ) (e : σ) (m : σ → σ → Col → ℂ) (ss : List σ) (v : Col → ℂ) : Prop :=
  ∃ u : Col → ℂ, LitF nL base (wT lt [foldS op e ss]) .empty 1 0 (fun _ x => single u x) ∧
    ∀ c, v c = u c * treeFac op e m ss c

/-- Under the unit and product literal forms, every spider tree of the sort data is admissible. -/
theorem treeAdm_spider (hlt : ∀ s, nL (lt s) = q) (op : σ → σ → σ) (e : σ)
    (m : σ → σ → Col → ℂ)
    (hη : LitF nL base .empty (wT lt [e]) 0 1 fun y _ => single (fun _ : Col => (1 : ℂ)) y)
    (hμ : ∀ r s, LitF nL base (wT lt [r, s]) (wT lt [op r s]) 2 1 (prodT (m r s))) :
    ∀ ss v, TreeAdm nL base lt op e m ss v → RealizedMem nL base lt ss (spiderEff v) := by
  rintro ss v ⟨u, hu, hv⟩
  have h := realized_spider hlt op e m hη hμ ss hu
  have hv' : (fun c => u c * treeFac op e m ss c) = v := funext fun c => (hv c).symm
  rwa [hv'] at h

/-- **The transposed edge weight** on the reversed pair of sorts: the edge state turned by half a
revolution (a rotation of its effect), with no symmetry generator. -/
theorem edgeWs_transpose (hlt : ∀ s, nL (lt s) = q) (dl : σ → σ) (hdl : ∀ s, dl (dl s) = s)
    (γ : σ → Col → ℂ) (hγ : ∀ s c, γ s c * star (γ s c) = 1)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, dl s]) 0 2 fun y _ => pairD (γ s) y) {s s' : σ}
    {ω : Matrix Col Col ℂ} (hω : ω ∈ edgeWs nL base lt s s') :
    ω.transpose ∈ edgeWs nL base lt s' s := by
  have he : RealizedMem nL base lt [s, s'] fun x => star (pairM ω x) := LitF.adjoint hω
  have hr := realized_rot hlt dl hdl γ hγ hcup s [s'] _ he
  refine (LitF.adjoint hr).congr fun y x hy _ => ?_
  match y, hy with
  | [a, b], _ => simp [pairM]

/-- **Drawn two-mark tables as literal expressions** (Theorem 41.3 and Section 43): the
two-mark table of every drawn graph whose vertex rows carry admissible spiders is a literal
expression from the word of two strands of the self-dual output sort `sA` to the empty word, when
the cups `[a = b] · γ s a` on `[s, dl s]` are literal expressions with `|γ s a| = 1` (the coordinate
cup at `sA`), the admissible spiders are realized, and the edge state of `W` on the sorts of the two
ends of every graph edge is a literal expression. -/
theorem twoMark_realized (hlt : ∀ s, nL (lt s) = q) (dl : σ → σ) (hdl : ∀ s, dl (dl s) = s)
    (γ : σ → Col → ℂ) (hγ : ∀ s c, γ s c * star (γ s c) = 1)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, dl s]) 0 2 fun y _ => pairD (γ s) y)
    (Adm : List σ → (Col → ℂ) → Prop)
    (hsp : ∀ ss u, Adm ss u → RealizedMem nL base lt ss (spiderEff u)) (sA : σ) (hdlA : dl sA = sA)
    (hγA : ∀ c, γ sA c = 1) {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0]
    (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0) (D : SymPlGH.OrderedBoundaryDrawing G)
    (W : Matrix Col Col ℂ) (wt : V → Col → ℂ) (srt : Port E0 → σ)
    (hA : ∀ i b, srt (.inr i, b) = sA)
    (hW : ∀ e, W ∈ edgeWs nL base lt (srt (.inl e, true)) (srt (.inl e, false)))
    (hAdm : ∀ (u : Fin 2 ⊕ V) (w : List (Port E0)), w.Nodup →
      (∀ p, p ∈ w ↔ portAt G p = some u) → Adm (psorts srt w) (markWeight wt u)) :
    LitF nL base (wT lt [sA, sA]) .empty 2 0 fun _ x =>
      match x with
      | [x₀, x₁] => Negative.gval G W wt ![x₀, x₁]
      | _ => 0 := by
  let S := realizedPlane hlt dl hdl γ hγ hcup Adm hsp
  have hcapE : ∀ s, S.mem [s, dl s] (pairD fun c => star (γ s c)) := fun s =>
    (LitF.adjoint (hcup s)).congr fun _ x _ _ => star_pairD _ x
  have hcupA : LitF nL base .empty (wT lt [sA, sA]) 0 2 fun y _ => pairD (γ sA) y := by
    have := hcup sA; rwa [hdlA] at this
  have h1 : ∀ i b, (1 : Matrix Col Col ℂ) ∈ edgeWs nL base lt (srt (.inr i, b)) (srt (.inr i, !b)) :=
    fun i b => by
      rw [hA, hA]
      exact hcupA.congr fun y _ hy _ => by
        match y, hy with
        | [a, b], _ => by_cases h : a = b <;> simp [pairD, pairM, h, hγA, Matrix.one_apply]
  have hδ : S.mem [sA, sA] (pairD fun _ => 1) := by
    have := hcapE sA
    rw [hdlA] at this
    exact this.congr fun _ x _ _ => by simp only [hγA, star_one]
  have hcupW : ∀ s, Matrix.diagonal (γ s) ∈ edgeWs nL base lt s (dl s) := fun s =>
    (hcup s).congr fun y _ hy _ => by
      match y, hy with
      | [a, b], _ => by_cases h : a = b <;> simp [pairD, pairM, h, Matrix.diagonal_apply_ne]
  have hgg : ∀ s c, (fun s c => star (γ s c)) s c * γ s c = 1 := fun s c => by
    rw [mul_comm]; exact hγ s c
  obtain ⟨t, ht, htab⟩ := twoMark_mem_planeEffects S dl sA γ (fun s c => star (γ s c)) G D W wt
    srt hdlA (fun i => hA i true) hW (fun e => edgeWs_transpose hlt dl hdl γ hγ hcup (hW e)) h1 hδ
    hcapE hcupW hgg hAdm
  refine LitF.congr ht fun _ x _ hx => ?_
  match x, hx with
  | [x₀, x₁], _ => exact htab x₀ x₁

end SymPlGH.Decision.Diagram
