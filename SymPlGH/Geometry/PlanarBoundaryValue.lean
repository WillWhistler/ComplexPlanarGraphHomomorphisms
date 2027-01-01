module

public import SymPlGH.Even.Direct.RecordHierarchy
public import SymPlGH.Source.VertexRows
public import SymPlGH.Util.SharedFacts

/-!
# The value of a plane network with one boundary row lies in every term class

A plane network on a combinatorial map: the rows (vertices, darts in rotation
order) are one **boundary row** and interior rows, each interior row carrying a
positional tensor read on the colours of its darts in rotation order. The value is
the sum over the colourings of the darts that agree on the two darts of every edge
of the product of the interior tensors, read as a tensor of the colours of the
boundary darts in reverse rotation order (the order in which the interior reads
them).

* `TermClass M`: a family of positional tensors closed under the plane operations:
  pointwise equality, the scalar `1` on no legs, the identity on two legs, rotation
  of the legs, juxtaposition and the contraction of two adjacent legs.
* `boundaryValue_mem`: **for a planar map, if every interior tensor is a member, the
  value is a member on the boundary.**

The proof follows a planar elimination of the map
(`SymPlGH.Record.Direct.PlanarElimination`), as `SymPlGH.Geometry.exists_boundaryState`
does for states without values: a contraction between two interior rows is a rotation,
a juxtaposition and one contraction; a contraction of an interior row `b' :: R` into the
boundary row `b :: L` is its juxtaposition with the boundary value, the contractions of
`R` against the mates of `R`, innermost first, and a rotation; the deletion of an
adjacent loop is a contraction in an interior row and the identity at the boundary row.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Geometry

open SymPlGH.Source SymPlGH.Source.Rows
open scoped Classical

variable {I K : Type} [Fintype I] [CommRing K]

/-- **A term class** of positional tensors: closed under the plane operations. -/
structure TermClass (M : ℕ → (List I → K) → Prop) : Prop where
  congr : ∀ {n : ℕ} {f g : List I → K}, M n f → (∀ l : List I, l.length = n → f l = g l) → M n g
  unit : M 0 fun _ => 1
  cup : M 2 fun l => match l with
    | [a, b] => if a = b then 1 else 0
    | _ => 0
  rotate : ∀ {n : ℕ} {f : List I → K}, M n f → M n fun l => f (l.rotate 1)
  juxt : ∀ {m n : ℕ} {f g : List I → K}, M m f → M n g →
    M (m + n) fun l => f (l.take m) * g (l.drop m)
  contract : ∀ {m k : ℕ} {f : List I → K}, M (m + 2 + k) f →
    M (m + k) fun l => ∑ z, f (l.take m ++ z :: z :: l.drop m)

variable {M : ℕ → (List I → K) → Prop}

/-- A conditional with a true condition is its first branch. -/
alias ite_of_pos := SymPlGH.Shared.ite_of_2

/-- A conditional with a false condition is its second branch. -/
alias ite_of_neg := SymPlGH.Shared.ite_of_not_2

namespace TermClass

/-- Term classes are closed under cyclic rotation of the boundary row. -/
theorem rotateN (cls : TermClass M) {n : ℕ} {f : List I → K} (hf : M n f) (k : ℕ) :
    M n fun l => f (l.rotate k) := by
  induction k with
  | zero => exact cls.congr hf fun l _ => by simp
  | succ k ih =>
      refine cls.congr (cls.rotate ih) fun l _ => ?_
      simp only [List.rotate_rotate, Nat.add_comm k 1]

/-- A member read through a rotation of its legs. -/
theorem rotated (cls : TermClass M) {n : ℕ} {f : List I → K} (hf : M n f) (k : ℕ) :
    M n fun l => f (l.rotate (n - k % n)) := cls.rotateN hf _

end TermClass

/-! ### Splitting the colourings at two darts -/

section Split

variable {n n' : ℕ} (e : Fin n' ↪ Fin n) {d d' : Fin n}

/-- The colouring of the big map from a colouring of the small one and two colours. -/
def glue (c : Fin n' → I) (z z' : I) (a : Fin n) : I :=
  if h : a ∈ Set.range e then c ((Equiv.ofInjective e e.injective).symm ⟨a, h⟩)
  else if a = d then z else z'

/-- The glued colouring agrees with `c` on embedded boundary ports. -/
theorem glue_embed (c : Fin n' → I) (z z' : I) (b : Fin n') :
    glue e (d := d) c z z' (e b) = c b := by
  have h : e b ∈ Set.range e := ⟨b, rfl⟩
  simp only [glue, h, ↓reduceDIte]
  congr 1
  apply (Equiv.ofInjective e e.injective).injective
  simp

variable (hrange : ∀ a, a ∈ Set.range e ↔ a ≠ d ∧ a ≠ d') (hdd : d ≠ d')
include hrange

/-- The glued colouring takes `z` at `d`. -/
theorem glue_left (c : Fin n' → I) (z z' : I) : glue e (d := d) c z z' d = z := by
  have h : d ∉ Set.range e := fun h => ((hrange d).mp h).1 rfl
  simp [glue, h]

include hdd in
/-- The glued colouring takes `z'` at `d'`. -/
theorem glue_right (c : Fin n' → I) (z z' : I) : glue e (d := d) c z z' d' = z' := by
  have h : d' ∉ Set.range e := fun h => ((hrange d').mp h).2 rfl
  simp [glue, h, Ne.symm hdd]

include hdd in
/-- **Splitting the colourings** at the two darts outside the range. -/
theorem sum_split (F : (Fin n → I) → K) :
    ∑ c, F c = ∑ c' : Fin n' → I, ∑ z, ∑ z', F (glue e (d := d) c' z z') := by
  let toFun : (Fin n → I) → (Fin n' → I) × I × I := fun c => (c ∘ e, c d, c d')
  let invFun : (Fin n' → I) × I × I → (Fin n → I) := fun p => glue e (d := d) p.1 p.2.1 p.2.2
  have left : ∀ c, invFun (toFun c) = c := by
    intro c
    funext a
    by_cases ha : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := ha
      exact glue_embed e _ _ _ b
    · by_cases had : a = d
      · subst had; exact glue_left e hrange _ _ _
      · have had' : a = d' := by
          by_contra h'
          exact ha ((hrange a).mpr ⟨had, h'⟩)
        subst had'
        exact glue_right e hrange hdd _ _ _
  have right : ∀ p, toFun (invFun p) = p := by
    rintro ⟨c, z, z'⟩
    simp only [toFun, invFun, Prod.mk.injEq]
    refine ⟨funext fun b => glue_embed e _ _ _ b, glue_left e hrange _ _ _,
      glue_right e hrange hdd _ _ _⟩
  let eqv : (Fin n → I) ≃ (Fin n' → I) × I × I := ⟨toFun, invFun, left, right⟩
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

end Split

section Consistent

variable {n n' : ℕ} (e : Fin n' ↪ Fin n) {d d' : Fin n} (pair : Fin n → Fin n) (pair' : Fin n' → Fin n')
  (hrange : ∀ a, a ∈ Set.range e ↔ a ≠ d ∧ a ≠ d') (hdd : d ≠ d')
  (pairs : ∀ b, e (pair' b) = pair (e b)) (hpd : pair d = d') (hpd' : pair d' = d)
include hrange hdd pairs hpd hpd'

/-- A glued colouring agrees on the two darts of every edge exactly when the small
colouring does and the two colours agree. -/
theorem glue_consistent (c : Fin n' → I) (z z' : I) :
    (∀ a, glue e (d := d) c z z' (pair a) = glue e (d := d) c z z' a) ↔
      (∀ b, c (pair' b) = c b) ∧ z' = z := by
  constructor
  · intro h
    refine ⟨fun b => ?_, ?_⟩
    · have := h (e b)
      rwa [← pairs, glue_embed, glue_embed] at this
    · have := h d
      rwa [hpd, glue_left e hrange, glue_right e hrange hdd] at this
  · rintro ⟨h, rfl⟩ a
    by_cases ha : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := ha
      rw [← pairs, glue_embed, glue_embed, h]
    · by_cases had : a = d
      · subst had
        rw [hpd, glue_left e hrange, glue_right e hrange hdd]
      · have had' : a = d' := by
          by_contra h'
          exact ha ((hrange a).mpr ⟨had, h'⟩)
        subst had'
        rw [hpd', glue_left e hrange, glue_right e hrange hdd]

/-- **The consistent colourings split** at an edge outside the range. -/
theorem sum_consistent (P : (Fin n → I) → Prop) [DecidablePred P] (F : (Fin n → I) → K) :
    (∑ c : Fin n → I, if (∀ a, c (pair a) = c a) ∧ P c then F c else 0) =
      ∑ c' : Fin n' → I, if (∀ b, c' (pair' b) = c' b) then
        ∑ z, (if P (glue e (d := d) c' z z) then F (glue e (d := d) c' z z) else 0) else 0 := by
  rw [sum_split e hrange hdd]
  refine Finset.sum_congr rfl fun c' _ => ?_
  by_cases hc : ∀ b, c' (pair' b) = c' b
  · rw [ite_of_pos hc]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z]
    · have h := (glue_consistent e pair pair' hrange hdd pairs hpd hpd' c' z z).mpr ⟨hc, rfl⟩
      by_cases hP : P (glue e (d := d) c' z z)
      · simp [h, hP]
      · simp [hP]
    · intro z' _ hz'
      have h : ¬ ∀ a, glue e (d := d) c' z z' (pair a) = glue e (d := d) c' z z' a := fun h =>
        hz' ((glue_consistent e pair pair' hrange hdd pairs hpd hpd' c' z z').mp h).2
      simp [h]
    · simp
  · rw [ite_of_neg hc]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => ?_
    have h : ¬ ∀ a, glue e (d := d) c' z z' (pair a) = glue e (d := d) c' z z' a := fun h =>
      hc ((glue_consistent e pair pair' hrange hdd pairs hpd hpd' c' z z').mp h).1
    simp [h]

end Consistent

/-- Mapping through the glued colouring agrees with `c` on embedded rows. -/
theorem map_glue {n n' : ℕ} (e : Fin n' ↪ Fin n) {d : Fin n} (c : Fin n' → I) (z z' : I)
    (row : List (Fin n')) : (row.map e).map (glue e (d := d) c z z') = row.map c := by
  simp [Function.comp_def, glue_embed]

/-! ### Rotations -/

section Rotation

/-- A member read on a row is a member read on any rotation of the row. -/
theorem exists_rotated (cls : TermClass M) {α : Type} {row row' : List α} {g : List I → K}
    (hg : M row.length g) (h : row ~r row') :
    ∃ g' : List I → K, M row'.length g' ∧ ∀ c : α → I, g' (row'.map c) = g (row.map c) := by
  obtain ⟨j, hj⟩ := h.symm
  refine ⟨fun l => g (l.rotate j), ?_, fun c => ?_⟩
  · rw [← h.perm.length_eq]
    exact cls.rotateN hg j
  · simp only
    rw [← List.map_rotate, hj]

end Rotation

/-! ### Nested contractions -/

/-- Summing over tuples whose list is `l` selects `l`. -/
theorem sum_ofFn_eq {r : ℕ} (l : List I) (hl : l.length = r) (G : List I → K) :
    (∑ u : Fin r → I, if List.ofFn u = l then G (List.ofFn u) else 0) = G l := by
  subst hl
  rw [Finset.sum_eq_single l.get]
  · rw [List.ofFn_get]
    simp
  · intro u _ hu
    have : List.ofFn u ≠ l := fun h => hu (List.ofFn_injective (h.trans (List.ofFn_get l).symm))
    simp [this]
  · simp

/-- A sum over tuples of length `r + 1` splits as a sum over the initial part and the last entry. -/
theorem sum_snoc {r : ℕ} (F : (Fin (r + 1) → I) → K) :
    ∑ u, F u = ∑ u : Fin r → I, ∑ w, F (Fin.snoc u w) := by
  rw [← (Fin.snocEquiv fun _ => I).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- **Nested contractions**: `r` legs after the first `p` contracted against the next `r`
legs in reverse order, innermost first. -/
theorem TermClass.nested (cls : TermClass M) (p z : ℕ) :
    ∀ (r : ℕ) {f : List I → K}, M (p + (r + r) + z) f →
      M (p + z) fun l => ∑ u : Fin r → I,
        f (l.take p ++ (List.ofFn u ++ ((List.ofFn u).reverse ++ l.drop p)))
  | 0, f, hf => cls.congr (by simpa using hf) fun l _ => by simp
  | r + 1, f, hf => by
      have h1 : M (p + r + 2 + (r + z)) f := by
        rw [show p + r + 2 + (r + z) = p + (r + 1 + (r + 1)) + z by omega]; exact hf
      have h2 := cls.contract h1
      have h3 : M (p + (r + r) + z) fun l => ∑ w, f (l.take (p + r) ++ w :: w :: l.drop (p + r)) := by
        rw [show p + (r + r) + z = p + r + (r + z) by omega]; exact h2
      refine cls.congr (TermClass.nested cls p z r h3) fun l hl => ?_
      rw [sum_snoc]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      have hu : (List.ofFn u).length = r := List.length_ofFn
      have hp : (l.take p).length = p := by simp; omega
      have hsnoc : List.ofFn (Fin.snoc u w : Fin (r + 1) → I) = List.ofFn u ++ [w] := by
        rw [List.ofFn_succ']
        simp
      have hsplit : l.take p ++ (List.ofFn u ++ ((List.ofFn u).reverse ++ l.drop p)) =
          (l.take p ++ List.ofFn u) ++ ((List.ofFn u).reverse ++ l.drop p) := by simp
      have hlen : (l.take p ++ List.ofFn u).length = p + r := by simp [hu, hp]
      rw [hsplit, List.take_left' hlen, List.drop_left' hlen, hsnoc]
      simp

/-! ### The value -/

/-- **The value of a plane network** with the boundary row `boundary` and interior rows
carrying positional tensors: the sum over the colourings agreeing on the two darts of every
edge, as a tensor of the colours of the boundary darts in reverse rotation order. -/
def bval (code : MapCode) (boundary : List (Fin code.dartCount))
    (interior : List (List (Fin code.dartCount) × (List I → K))) (x : List I) : K :=
  ∑ c : Fin code.dartCount → I, if (∀ a, c (code.pairing a) = c a) ∧ (boundary.map c).reverse = x
    then (interior.map fun p => p.2 (p.1.map c)).prod else 0

/-- The boundary value does not depend on the interior choice. -/
theorem bval_congr (code : MapCode) (B : List (Fin code.dartCount))
    {int int' : List (List (Fin code.dartCount) × (List I → K))}
    (h : ∀ c : Fin code.dartCount → I,
      (int.map fun p => p.2 (p.1.map c)).prod = (int'.map fun p => p.2 (p.1.map c)).prod) :
    bval code B int = bval code B int' := by
  funext x
  unfold bval
  simp only [h]

/-- The boundary value is invariant under rotating the boundary. -/
theorem bval_rotate (code : MapCode) {B B' : List (Fin code.dartCount)} {j : ℕ} (hj : B'.rotate j = B)
    (int : List (List (Fin code.dartCount) × (List I → K))) (x : List I) (hx : x.length = B.length) :
    bval code B int x = bval code B' int (x.rotate (x.length - (x.length - j % x.length) % x.length)) := by
  unfold bval
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlen : (B'.map c).length = x.length := by
    rw [List.length_map, hx, ← hj, List.length_rotate]
  have hiff : (B.map c).reverse = x ↔
      (B'.map c).reverse = x.rotate (x.length - (x.length - j % x.length) % x.length) := by
    rw [← hj, List.map_rotate, List.reverse_rotate, List.rotate_eq_iff, hlen]
  simp only [hiff]

/-- A value on a rotated boundary row. -/
theorem mem_bval_of_rotated (cls : TermClass M) (code : MapCode) {B B' : List (Fin code.dartCount)}
    (h : B ~r B') (int : List (List (Fin code.dartCount) × (List I → K)))
    (hB' : M B'.length (bval code B' int)) : M B.length (bval code B int) := by
  obtain ⟨j, hj⟩ := h.symm
  have hl : B'.length = B.length := by rw [← hj, List.length_rotate]
  rw [hl] at hB'
  refine cls.congr (cls.rotateN hB' (B.length - (B.length - j % B.length) % B.length)) fun x hx => ?_
  rw [bval_rotate code hj int x hx, hx]

/-! ### Rows of the smaller map -/

section Zip

variable {n n' : ℕ} (e : Fin n' ↪ Fin n)

/-- The first components of the zipped list are `rr`. -/
theorem zip_fst (rr : List (List (Fin n'))) (rest : List (List (Fin n) × (List I → K)))
    (h : rr.length = rest.length) : (List.zipWith (fun r p => (r, p.2)) rr rest).map Prod.fst = rr := by
  induction rr generalizing rest with
  | nil => rfl
  | cons r rr ih =>
      rcases rest with _ | ⟨p, rest⟩
      · simp at h
      · simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
        exact ih rest (by simpa using h)

/-- If the rows `rr` map under `e` to the rows of `rest` and the colourings agree along `e`, the
    product of the row values over the zipped rows equals the product over `rest`. -/
theorem zip_prod (rr : List (List (Fin n'))) (rest : List (List (Fin n) × (List I → K)))
    (h : rr.map (List.map e) = rest.map Prod.fst) (c' : Fin n' → I) (C : Fin n → I)
    (hC : ∀ b, C (e b) = c' b) :
    ((List.zipWith (fun r p => (r, p.2)) rr rest).map fun q => q.2 (q.1.map c')).prod =
      (rest.map fun p => p.2 (p.1.map C)).prod := by
  induction rr generalizing rest with
  | nil =>
      rcases rest with _ | ⟨p, rest⟩
      · rfl
      · simp at h
  | cons r rr ih =>
      rcases rest with _ | ⟨p, rest⟩
      · simp at h
      · simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.zipWith_cons_cons, List.map_cons, List.prod_cons]
        rw [ih rest h.2, ← h.1]
        simp [Function.comp_def, hC]

/-- If the mapped rows agree with the first components of `rest` and `M` holds for every entry of
    `rest`, then `M` holds for every pair of the zipped list. -/
theorem zip_mem (rr : List (List (Fin n'))) (rest : List (List (Fin n) × (List I → K)))
    (h : rr.map (List.map e) = rest.map Prod.fst) (hm : ∀ p ∈ rest, M p.1.length p.2) :
    ∀ q ∈ List.zipWith (fun r p => (r, p.2)) rr rest, M q.1.length q.2 := by
  induction rr generalizing rest with
  | nil => simp
  | cons r rr ih =>
      rcases rest with _ | ⟨p, rest⟩
      · simp at h
      · simp only [List.map_cons, List.cons.injEq] at h
        intro q hq
        simp only [List.zipWith_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · have := hm p List.mem_cons_self
          rw [← h.1, List.length_map] at this
          exact this
        · exact ih rest h.2 (fun p' hp' => hm p' (List.mem_cons_of_mem _ hp')) q hq

end Zip

/-! ### The elimination steps -/

/-- Appending single elements is injective. -/
theorem append_single_iff {α : Type} {s t : List α} {z w : α} :
    s ++ [z] = t ++ [w] ↔ s = t ∧ z = w := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨h1, List.singleton_inj.mp h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Summing a conditional indicator selects `w`. -/
theorem sum_ite_and_eq {α : Type} [Fintype α] [DecidableEq α] (A : Prop) [Decidable A] (w : α)
    (F : α → K) : (∑ z, if A ∧ z = w then F z else 0) = if A then F w else 0 := by
  rw [Finset.sum_eq_single w]
  · by_cases hA : A <;> simp [hA]
  · intro z _ hz; simp [hz]
  · simp

/-- **Contraction of an interior row into the boundary row** `b :: L`: the interior row
`b' :: R` (with `b'` the mate of `b`) is juxtaposed with the value of the smaller map, `R` is
contracted against its mates innermost first, and the legs are rotated. -/
theorem step_boundary (cls : TermClass M) {code small : MapCode} (well : code.WellFormed)
    (e : Fin small.dartCount ↪ Fin code.dartCount) {b : Fin code.dartCount}
    (hrange : ∀ a, a ∈ Set.range e ↔ a ≠ b ∧ a ≠ code.pairing b)
    (pairs : ∀ x, e (small.pairing x) = code.pairing (e x))
    {L R : List (Fin code.dartCount)} {rest : List (List (Fin code.dartCount) × (List I → K))}
    {gV : List I → K} {rB : List (Fin small.dartCount)} {rrest : List (List (Fin small.dartCount))}
    (hB : rB.map e = L ++ R) (hrest : rrest.map (List.map e) = rest.map Prod.fst)
    (ih : M rB.length (bval small rB (List.zipWith (fun r p => (r, p.2)) rrest rest)))
    (hV : M (R.length + 1) gV) :
    M (b :: L).length (bval code (b :: L) ((code.pairing b :: R, gV) :: rest)) := by
  set Z' := List.zipWith (fun r p => (r, p.2)) rrest rest with hZ'
  set Vs := bval small rB Z' with hVs
  have hlenB : rB.length = L.length + R.length := by
    have := congrArg List.length hB
    simpa using this
  have hbb : b ≠ code.pairing b := (well.2.2 b).symm
  have hT : M (1 + (R.length + R.length) + L.length)
      fun l => gV (l.take (R.length + 1)) * Vs (l.drop (R.length + 1)) := by
    rw [show 1 + (R.length + R.length) + L.length = R.length + 1 + rB.length by omega]
    exact cls.juxt hV ih
  have hN := cls.rotateN (cls.nested 1 L.length R.length hT) L.length
  -- the value identity
  have key : ∀ (xL : List I) (w : I), xL.length = L.length →
      bval code (b :: L) ((code.pairing b :: R, gV) :: rest) (xL ++ [w]) =
        ∑ u : Fin R.length → I, gV (w :: List.ofFn u) * Vs ((List.ofFn u).reverse ++ xL) := by
    intro xL w hxL
    -- both sides as one sum over the colourings of the smaller map
    have common : ∀ c' : Fin small.dartCount → I, (∀ x, c' (small.pairing x) = c' x) →
        (∑ z, if ((b :: L).map (glue e (d := b) c' z z)).reverse = xL ++ [w] then
          (((code.pairing b :: R, gV) :: rest).map fun p => p.2 (p.1.map (glue e (d := b) c' z z))).prod
          else 0) =
        if ((rB.map c').take L.length).reverse = xL then
          gV (w :: (rB.map c').drop L.length) * (Z'.map fun q => q.2 (q.1.map c')).prod else 0 := by
      intro c' _
      have hsplit : ∀ z, rB.map c' = L.map (glue e (d := b) c' z z) ++ R.map (glue e (d := b) c' z z) := by
        intro z
        rw [← List.map_append, ← hB, map_glue]
      have hL : ∀ z, L.map (glue e (d := b) c' z z) = (rB.map c').take L.length := by
        intro z
        rw [hsplit z, List.take_left' (by simp)]
      have hR : ∀ z, R.map (glue e (d := b) c' z z) = (rB.map c').drop L.length := by
        intro z
        rw [hsplit z, List.drop_left' (by simp)]
      have hcond : ∀ z, ((b :: L).map (glue e (d := b) c' z z)).reverse = xL ++ [w] ↔
          ((rB.map c').take L.length).reverse = xL ∧ z = w := by
        intro z
        rw [List.map_cons, List.reverse_cons, glue_left e hrange, hL z, append_single_iff]
      simp only [hcond]
      simp only [List.map_cons, List.prod_cons, glue_right e hrange hbb, hR]
      rw [sum_ite_and_eq]
      congr 2
      exact (zip_prod e rrest rest hrest c' _ fun x => glue_embed e c' w w x).symm
    unfold bval
    rw [sum_consistent e code.pairing small.pairing hrange hbb pairs rfl (well.2.1 b)
      (fun c => ((b :: L).map c).reverse = xL ++ [w])
      (fun c => (((code.pairing b :: R, gV) :: rest).map fun p => p.2 (p.1.map c)).prod)]
    simp only [hVs, bval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    by_cases hc : ∀ x, c' (small.pairing x) = c' x
    · rw [ite_of_pos hc, common c' hc]
      have hlen : ((rB.map c').drop L.length).length = R.length := by simp [hlenB]
      have hcond : ∀ u : Fin R.length → I, ((∀ x, c' (small.pairing x) = c' x) ∧
          (rB.map c').reverse = (List.ofFn u).reverse ++ xL) ↔
          (List.ofFn u = (rB.map c').drop L.length ∧ ((rB.map c').take L.length).reverse = xL) := by
        intro u
        rw [← List.take_append_drop L.length (rB.map c'), List.reverse_append]
        simp only [List.take_append_drop]
        constructor
        · rintro ⟨-, h⟩
          obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hlen])
          exact ⟨(List.reverse_inj.mp h1).symm, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨hc, by rw [h1, h2]⟩
      simp only [hcond, mul_ite, mul_zero]
      have := sum_ofFn_eq ((rB.map c').drop L.length) hlen fun U =>
        if ((rB.map c').take L.length).reverse = xL then
          gV (w :: U) * (Z'.map fun q => q.2 (q.1.map c')).prod else 0
      simp only [ite_and] at this ⊢
      rw [← this]
    · rw [ite_of_neg hc]
      symm
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hc]
  refine cls.congr (n := (b :: L).length) (by rw [List.length_cons, Nat.add_comm]; exact hN)
    fun x hx => ?_
  obtain ⟨xL, w, rfl⟩ : ∃ xL w, x = xL ++ [w] := by
    rcases List.eq_nil_or_concat x with h | ⟨xL, w, h⟩
    · subst h; simp at hx
    · exact ⟨xL, w, by rw [h, List.concat_eq_append]⟩
  have hxL : xL.length = L.length := by simpa using hx
  rw [key xL w hxL]
  have hrot : (xL ++ [w]).rotate L.length = w :: xL := by
    rw [← hxL, List.rotate_append_length_eq]; rfl
  simp only [hrot]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu : (List.ofFn u).length = R.length := List.length_ofFn
  have hl : ([w] ++ List.ofFn u).length = R.length + 1 := by simp [hu]
  have e1 : (w :: xL).take 1 ++ (List.ofFn u ++ ((List.ofFn u).reverse ++ (w :: xL).drop 1)) =
      ([w] ++ List.ofFn u) ++ ((List.ofFn u).reverse ++ xL) := by simp
  rw [e1, List.take_left' hl, List.drop_left' hl]
  rfl

/-- The merged state of two interior rows joined by an edge. -/
def mergeState (m : ℕ) (g₁ g₂ : List I → K) (l : List I) : K :=
  ∑ z, g₁ (z :: l.take m) * g₂ (z :: l.drop m)

/-- Merging two states gives a state of the combined size. -/
theorem mem_merge (cls : TermClass M) {m k : ℕ} {g₁ g₂ : List I → K} (h₁ : M (m + 1) g₁)
    (h₂ : M (k + 1) g₂) : M (m + k) (mergeState m g₁ g₂) := by
  have hJ := cls.juxt (cls.rotateN h₁ m) h₂
  have hJ' : M (m + 2 + k) fun l => g₁ ((l.take (m + 1)).rotate m) * g₂ (l.drop (m + 1)) := by
    rw [show m + 2 + k = m + 1 + (k + 1) by omega]; exact hJ
  refine cls.congr (cls.contract hJ') fun l hl => ?_
  unfold mergeState
  refine Finset.sum_congr rfl fun z _ => ?_
  have hm : (l.take m).length = m := by simp; omega
  have hlen : (l.take m ++ [z]).length = m + 1 := by simp [hm]
  have e1 : l.take m ++ z :: z :: l.drop m = (l.take m ++ [z]) ++ (z :: l.drop m) := by simp
  have hrot := List.rotate_append_length_eq (l.take m) [z]
  rw [hm] at hrot
  rw [e1, List.take_left' hlen, List.drop_left' hlen, hrot]
  rfl

/-- **Contraction of an edge between two interior rows**: the value is the value of the
smaller map with the merged state. -/
theorem bval_merge {code small : MapCode} (well : code.WellFormed)
    (e : Fin small.dartCount ↪ Fin code.dartCount) {d : Fin code.dartCount}
    (hrange : ∀ a, a ∈ Set.range e ↔ a ≠ d ∧ a ≠ code.pairing d)
    (pairs : ∀ x, e (small.pairing x) = code.pairing (e x))
    {left right B : List (Fin code.dartCount)} {rest : List (List (Fin code.dartCount) × (List I → K))}
    {g₁ g₂ : List I → K} {r₀ rB : List (Fin small.dartCount)} {rrest : List (List (Fin small.dartCount))}
    (h₀ : r₀.map e = left ++ right) (hB : rB.map e = B)
    (hrest : rrest.map (List.map e) = rest.map Prod.fst) :
    bval code B ((d :: left, g₁) :: (code.pairing d :: right, g₂) :: rest) =
      bval small rB ((r₀, mergeState left.length g₁ g₂) ::
        List.zipWith (fun r p => (r, p.2)) rrest rest) := by
  have hdd : d ≠ code.pairing d := (well.2.2 d).symm
  funext x
  unfold bval
  rw [sum_consistent e code.pairing small.pairing hrange hdd pairs rfl (well.2.1 d)
    (fun c => (B.map c).reverse = x)
    (fun c => (((d :: left, g₁) :: (code.pairing d :: right, g₂) :: rest).map
      fun p => p.2 (p.1.map c)).prod)]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have hBc : ∀ z, B.map (glue e (d := d) c' z z) = rB.map c' := fun z => by rw [← hB, map_glue]
  have hsplit : ∀ z, r₀.map c' = left.map (glue e (d := d) c' z z) ++ right.map (glue e (d := d) c' z z) :=
    fun z => by rw [← List.map_append, ← h₀, map_glue]
  have hL : ∀ z, left.map (glue e (d := d) c' z z) = (r₀.map c').take left.length := fun z => by
    rw [hsplit z, List.take_left' (by simp)]
  have hR : ∀ z, right.map (glue e (d := d) c' z z) = (r₀.map c').drop left.length := fun z => by
    rw [hsplit z, List.drop_left' (by simp)]
  have hprod : ∀ z, (rest.map fun p => p.2 (p.1.map (glue e (d := d) c' z z))).prod =
      ((List.zipWith (fun r p => (r, p.2)) rrest rest).map fun q => q.2 (q.1.map c')).prod :=
    fun z => (zip_prod e rrest rest hrest c' _ fun y => glue_embed e c' z z y).symm
  by_cases hc : ∀ y, c' (small.pairing y) = c' y
  · by_cases hx : (rB.map c').reverse = x
    · rw [ite_of_pos hc, ite_of_pos (⟨hc, hx⟩ : _ ∧ _)]
      simp only [hBc, hx, ↓reduceIte, List.map_cons, List.prod_cons, glue_left e hrange,
        glue_right e hrange hdd, hL, hR, hprod, mergeState, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    · rw [ite_of_pos hc, ite_of_neg (fun h : _ ∧ _ => hx h.2)]
      simp [hBc, hx]
  · rw [ite_of_neg hc, ite_of_neg (fun h : _ ∧ _ => hc h.1)]

/-- **Deletion of an adjacent loop in an interior row**. -/
theorem bval_iloop {code small : MapCode} (well : code.WellFormed)
    (e : Fin small.dartCount ↪ Fin code.dartCount) {d : Fin code.dartCount}
    (hrange : ∀ a, a ∈ Set.range e ↔ a ≠ d ∧ a ≠ code.pairing d)
    (pairs : ∀ x, e (small.pairing x) = code.pairing (e x))
    {after B : List (Fin code.dartCount)} {rest : List (List (Fin code.dartCount) × (List I → K))}
    {g : List I → K} {r₀ rB : List (Fin small.dartCount)} {rrest : List (List (Fin small.dartCount))}
    (h₀ : r₀.map e = after) (hB : rB.map e = B)
    (hrest : rrest.map (List.map e) = rest.map Prod.fst) :
    bval code B ((d :: code.pairing d :: after, g) :: rest) =
      bval small rB ((r₀, fun l => ∑ z, g (z :: z :: l)) ::
        List.zipWith (fun r p => (r, p.2)) rrest rest) := by
  have hdd : d ≠ code.pairing d := (well.2.2 d).symm
  funext x
  unfold bval
  rw [sum_consistent e code.pairing small.pairing hrange hdd pairs rfl (well.2.1 d)
    (fun c => (B.map c).reverse = x)
    (fun c => (((d :: code.pairing d :: after, g) :: rest).map fun p => p.2 (p.1.map c)).prod)]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have hBc : ∀ z, B.map (glue e (d := d) c' z z) = rB.map c' := fun z => by rw [← hB, map_glue]
  have hA : ∀ z, after.map (glue e (d := d) c' z z) = r₀.map c' := fun z => by rw [← h₀, map_glue]
  have hprod : ∀ z, (rest.map fun p => p.2 (p.1.map (glue e (d := d) c' z z))).prod =
      ((List.zipWith (fun r p => (r, p.2)) rrest rest).map fun q => q.2 (q.1.map c')).prod :=
    fun z => (zip_prod e rrest rest hrest c' _ fun y => glue_embed e c' z z y).symm
  by_cases hc : ∀ y, c' (small.pairing y) = c' y
  · by_cases hx : (rB.map c').reverse = x
    · rw [ite_of_pos hc, ite_of_pos (⟨hc, hx⟩ : _ ∧ _)]
      simp only [hBc, hx, ↓reduceIte, List.map_cons, List.prod_cons, glue_left e hrange,
        glue_right e hrange hdd, hA, hprod, Finset.sum_mul]
    · rw [ite_of_pos hc, ite_of_neg (fun h : _ ∧ _ => hx h.2)]
      simp [hBc, hx]
  · rw [ite_of_neg hc, ite_of_neg (fun h : _ ∧ _ => hc h.1)]

/-- The identity on two legs. -/
def cupFn (l : List I) : K := match l with
  | [a, b] => if a = b then 1 else 0
  | _ => 0

/-- **Deletion of an adjacent loop at the boundary row**: the value of the smaller map
juxtaposed with the identity. -/
theorem bval_bloop {code small : MapCode} (well : code.WellFormed)
    (e : Fin small.dartCount ↪ Fin code.dartCount) {d : Fin code.dartCount}
    (hrange : ∀ a, a ∈ Set.range e ↔ a ≠ d ∧ a ≠ code.pairing d)
    (pairs : ∀ x, e (small.pairing x) = code.pairing (e x))
    {after : List (Fin code.dartCount)} {rest : List (List (Fin code.dartCount) × (List I → K))}
    {r₀ : List (Fin small.dartCount)} {rrest : List (List (Fin small.dartCount))}
    (h₀ : r₀.map e = after) (hrest : rrest.map (List.map e) = rest.map Prod.fst)
    (xa : List I) (w₁ w₂ : I) :
    bval code (d :: code.pairing d :: after) rest (xa ++ [w₁, w₂]) =
      bval small r₀ (List.zipWith (fun r p => (r, p.2)) rrest rest) xa * cupFn [w₁, w₂] := by
  have hdd : d ≠ code.pairing d := (well.2.2 d).symm
  unfold bval
  rw [sum_consistent e code.pairing small.pairing hrange hdd pairs rfl (well.2.1 d)
    (fun c => ((d :: code.pairing d :: after).map c).reverse = xa ++ [w₁, w₂])
    (fun c => (rest.map fun p => p.2 (p.1.map c)).prod), Finset.sum_mul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have hA : ∀ z, after.map (glue e (d := d) c' z z) = r₀.map c' := fun z => by rw [← h₀, map_glue]
  have hprod : ∀ z, (rest.map fun p => p.2 (p.1.map (glue e (d := d) c' z z))).prod =
      ((List.zipWith (fun r p => (r, p.2)) rrest rest).map fun q => q.2 (q.1.map c')).prod :=
    fun z => (zip_prod e rrest rest hrest c' _ fun y => glue_embed e c' z z y).symm
  have hcond : ∀ z, ((d :: code.pairing d :: after).map (glue e (d := d) c' z z)).reverse = xa ++ [w₁, w₂] ↔
      (r₀.map c').reverse = xa ∧ z = w₁ ∧ z = w₂ := by
    intro z
    rw [List.map_cons, List.map_cons, glue_left e hrange, glue_right e hrange hdd, hA]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h2
      exact ⟨h1, h2.1, h2.2⟩
    · rintro ⟨h1, rfl, rfl⟩
      rw [h1]
  by_cases hc : ∀ y, c' (small.pairing y) = c' y
  · rw [ite_of_pos hc]
    simp only [hcond, hprod]
    by_cases h12 : w₁ = w₂
    · subst h12
      simp only [and_self]
      rw [sum_ite_and_eq]
      simp [cupFn, hc]
    · rw [Finset.sum_eq_zero fun z _ => by
        rw [ite_eq_right_iff]; rintro ⟨-, rfl, rfl⟩; exact absurd rfl h12]
      simp [cupFn, h12]
  · rw [ite_of_neg hc]
    simp [hc]

/-! ### The elimination -/

/-- Replacing a selected interior row by a rotation with the rotated state keeps the value. -/
theorem bval_select (code : MapCode) (B : List (Fin code.dartCount))
    {int rest : List (List (Fin code.dartCount) × (List I → K))}
    {p : List (Fin code.dartCount) × (List I → K)} (perm : int.Perm (p :: rest))
    (row : List (Fin code.dartCount)) (g : List I → K)
    (hg : ∀ c : Fin code.dartCount → I, g (row.map c) = p.2 (p.1.map c)) :
    bval code B int = bval code B ((row, g) :: rest) := by
  apply bval_congr
  intro c
  rw [(perm.map fun p => p.2 (p.1.map c)).prod_eq]
  simp [hg]

/-- A row containing a dart whose rotation successor is its mate starts, after rotation,
with the dart and its mate. -/
theorem shape_of_adjacent {code : MapCode} (well : code.WellFormed) {dart : Fin code.dartCount}
    (adjacent : code.rotation dart = code.pairing dart) {row : List (Fin code.dartCount)}
    {rest : List (List (Fin code.dartCount))} (hrow : VertexRows code.rotation (row :: rest))
    (inRow : dart ∈ row) : ∃ after, row ~r (dart :: code.pairing dart :: after) := by
  obtain ⟨tail, rot⟩ := VertexRows.rotate_to_first inRow
  have h := hrow.rotate_head rot
  have follows := h.follows (dart :: tail) List.mem_cons_self dart List.mem_cons_self
  rcases tail with _ | ⟨b, after⟩
  · simp only [List.formPerm_singleton, Equiv.Perm.coe_one, id_eq] at follows
    exact absurd (adjacent ▸ follows).symm (well.2.2 dart)
  · have nd := (List.nodup_flatten.mp h.nodup).1 _ List.mem_cons_self
    rw [List.formPerm_apply_head dart b after nd] at follows
    exact ⟨after, (follows.trans adjacent) ▸ rot⟩

variable (M) in
/-- The statement proved along the elimination. -/
def BoundaryStatement (code : MapCode) : Prop :=
  ∀ (boundary : List (Fin code.dartCount)) (interior : List (List (Fin code.dartCount) × (List I → K))),
    VertexRows code.rotation (boundary :: interior.map Prod.fst) →
      (∀ p ∈ interior, M p.1.length p.2) → M boundary.length (bval code boundary interior)

/-- The boundary statement holds for the empty code. -/
theorem statement_empty (cls : TermClass M) {code : MapCode} (noDarts : code.dartCount = 0) :
    BoundaryStatement M code := by
  intro B int hr hm
  clear hr
  have none : ∀ a : Fin code.dartCount, False := fun a => absurd a.isLt (by omega)
  have hB : B = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ => none a
  subst hB
  have hrows : ∀ p ∈ int, p.1 = [] := fun p _ => List.eq_nil_iff_forall_not_mem.mpr fun a _ => none a
  have hprod : M 0 fun _ => (int.map fun p => p.2 []).prod := by
    induction int with
    | nil => simpa using cls.unit
    | cons p int ih =>
        have hp : M 0 p.2 := by simpa [hrows p List.mem_cons_self] using hm p List.mem_cons_self
        have := cls.juxt hp (ih (fun q hq => hm q (List.mem_cons_of_mem _ hq))
          (fun q hq => hrows q (List.mem_cons_of_mem _ hq)))
        exact cls.congr this fun l hl => by simp at hl; subst hl; simp
  let c₀ : Fin code.dartCount → I := fun a => (none a).elim
  refine cls.congr hprod fun l hl => ?_
  simp only [List.length_nil, List.length_eq_zero_iff] at hl
  subst hl
  unfold bval
  rw [Finset.sum_eq_single c₀ (fun c _ hc => absurd (funext fun a => (none a).elim) hc) (by simp)]
  have hc : ∀ a, c₀ (code.pairing a) = c₀ a := fun a => (none a).elim
  simp only [List.map_nil, List.reverse_nil, and_true, hc, implies_true, ↓reduceIte]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [hrows p hp]
  rfl

/-- The boundary statement is preserved by contraction. -/
theorem statement_contract (cls : TermClass M) {code : MapCode} (well : code.WellFormed)
    (dart : Fin code.dartCount)
    (distinct : ¬(code.rotationPermutation well).SameCycle dart (code.pairing dart))
    (ih : BoundaryStatement M (code.contractEdge well dart)) : BoundaryStatement M code := by
  intro B int hr hm
  set small := code.contractEdge well dart
  set embed := code.contractEdgeDart well dart
  have hrangeD : ∀ a, a ∈ Set.range embed ↔ a ≠ dart ∧ a ≠ code.pairing dart :=
    code.mem_range_contractEdgeDart well dart
  have pairs := code.contractEdge_pairing well dart
  have hpp : code.pairing (code.pairing dart) = dart := well.2.1 dart
  have hr' : VertexRows (code.rotationPermutation well) (B :: int.map Prod.fst) := hr
  have cov := hr.covers dart
  rw [List.flatten_cons, List.mem_append] at cov
  rcases cov with inB | inI
  · -- the dart is on the boundary row
    have pdIn : code.pairing dart ∈ (int.map Prod.fst).flatten := by
      have c := hr.covers (code.pairing dart)
      rw [List.flatten_cons, List.mem_append] at c
      exact c.resolve_left fun h => distinct (sameCycle_of_mem_vertexRow hr' List.mem_cons_self inB h)
    obtain ⟨row₂, hrow₂, in₂⟩ := List.mem_flatten.mp pdIn
    obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hrow₂
    have perm₂ : int.Perm (p₂ :: int.erase p₂) := List.perm_cons_erase hp₂
    obtain ⟨L, rotB⟩ := VertexRows.rotate_to_first inB
    obtain ⟨R, rot₂⟩ := VertexRows.rotate_to_first in₂
    have hr₃ : VertexRows code.rotation
        ((dart :: L) :: (code.pairing dart :: R) :: (int.erase p₂).map Prod.fst) := by
      have h := hr.perm ((perm₂.map Prod.fst).cons B)
      simp only [List.map_cons] at h
      exact (h.rotate_head rotB).rotate_second rot₂
    obtain ⟨raw, hraw, hrRaw⟩ := contractEdge_vertexRows code well dart hr₃
    rcases raw with _ | ⟨r₀, rrest⟩
    · simp at hraw
    simp only [List.map_cons, List.cons.injEq] at hraw
    obtain ⟨g', hg', hgv⟩ := exists_rotated cls (hm p₂ hp₂) rot₂
    have lens : rrest.length = (int.erase p₂).length := by simpa using congrArg List.length hraw.2
    have rows' : VertexRows small.rotation
        (r₀ :: (List.zipWith (fun r p => (r, p.2)) rrest (int.erase p₂)).map Prod.fst) := by
      rw [zip_fst rrest _ lens]; exact hrRaw
    have step := ih r₀ _ rows'
      (zip_mem embed rrest _ hraw.2 fun p hp => hm p (List.mem_of_mem_erase hp))
    have hb := step_boundary cls well embed hrangeD pairs hraw.1 hraw.2 step hg'
    rw [bval_select code B perm₂ (code.pairing dart :: R) g' hgv]
    exact mem_bval_of_rotated cls code rotB _ hb
  · obtain ⟨row₁, hrow₁, in₁⟩ := List.mem_flatten.mp inI
    obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hrow₁
    have perm₁ : int.Perm (p₁ :: int.erase p₁) := List.perm_cons_erase hp₁
    obtain ⟨left, rot₁⟩ := VertexRows.rotate_to_first in₁
    obtain ⟨g₁, hg₁, hgv₁⟩ := exists_rotated cls (hm p₁ hp₁) rot₁
    have hrI : VertexRows code.rotation (p₁.1 :: B :: (int.erase p₁).map Prod.fst) := by
      have h := hr.perm ((perm₁.map Prod.fst).cons B)
      simp only [List.map_cons] at h
      exact h.perm (List.Perm.swap _ _ _)
    have hm₁ : ∀ p ∈ int.erase p₁, M p.1.length p.2 := fun p hp => hm p (List.mem_of_mem_erase hp)
    have c := hr.covers (code.pairing dart)
    rw [List.flatten_cons, List.mem_append] at c
    rcases c with pdB | pdI
    · -- the mate is on the boundary row
      obtain ⟨right, rotB⟩ := VertexRows.rotate_to_first pdB
      have hr₃ := (hrI.rotate_head rot₁).rotate_second rotB
      obtain ⟨raw, hraw, hrRaw⟩ := contractEdge_vertexRows code well dart hr₃
      rcases raw with _ | ⟨r₀, rrest⟩
      · simp at hraw
      simp only [List.map_cons, List.cons.injEq] at hraw
      have lens : rrest.length = (int.erase p₁).length := by
        simpa using congrArg List.length hraw.2
      have hrot : r₀ ~r r₀.rotate left.length := ⟨_, rfl⟩
      have hmap : (r₀.rotate left.length).map embed = right ++ left := by
        rw [List.map_rotate, hraw.1, List.rotate_append_length_eq]
      have rows' : VertexRows small.rotation
          (r₀.rotate left.length :: (List.zipWith (fun r p => (r, p.2)) rrest (int.erase p₁)).map
            Prod.fst) := by
        rw [zip_fst rrest _ lens]; exact hrRaw.rotate_head hrot
      have step := ih _ _ rows' (zip_mem embed rrest _ hraw.2 hm₁)
      have hrange' : ∀ a, a ∈ Set.range embed ↔
          a ≠ code.pairing dart ∧ a ≠ code.pairing (code.pairing dart) := by
        intro a; rw [hpp, hrangeD, and_comm]
      have pairs' : ∀ x, embed (small.pairing x) = code.pairing (embed x) := pairs
      have hb := step_boundary cls well embed hrange' pairs' hmap hraw.2 step
        (gV := g₁) hg₁
      rw [hpp] at hb
      rw [bval_select code B perm₁ (dart :: left) g₁ hgv₁]
      exact mem_bval_of_rotated cls code rotB _ hb
    · -- the mate is on another interior row
      have pdRest : code.pairing dart ∈ ((int.erase p₁).map Prod.fst).flatten := by
        have c' := (perm₁.map Prod.fst).flatten.subset pdI
        simp only [List.map_cons, List.flatten_cons, List.mem_append] at c'
        exact c'.resolve_left fun h => distinct (sameCycle_of_mem_vertexRow
          (show VertexRows (code.rotationPermutation well) (p₁.1 :: B :: (int.erase p₁).map Prod.fst)
            from hrI) List.mem_cons_self in₁ h)
      obtain ⟨row₂, hrow₂, in₂⟩ := List.mem_flatten.mp pdRest
      obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hrow₂
      have perm₂ : (int.erase p₁).Perm (p₂ :: (int.erase p₁).erase p₂) := List.perm_cons_erase hp₂
      set rest₂ := (int.erase p₁).erase p₂
      obtain ⟨right, rot₂⟩ := VertexRows.rotate_to_first in₂
      obtain ⟨g₂, hg₂, hgv₂⟩ := exists_rotated cls (hm₁ p₂ hp₂) rot₂
      have hm₂ : ∀ p ∈ rest₂, M p.1.length p.2 := fun p hp => hm₁ p (List.mem_of_mem_erase hp)
      have hr₄ : VertexRows code.rotation (p₁.1 :: p₂.1 :: B :: rest₂.map Prod.fst) := by
        have h := hrI.perm (((perm₂.map Prod.fst).cons B).cons p₁.1)
        simp only [List.map_cons] at h
        exact h.perm ((List.Perm.swap _ _ _).cons _)
      obtain ⟨raw, hraw, hrRaw⟩ := contractEdge_vertexRows code well dart
        ((hr₄.rotate_head rot₁).rotate_second rot₂)
      rcases raw with _ | ⟨r₀, _ | ⟨rB, rrest⟩⟩
      · simp at hraw
      · simp at hraw
      simp only [List.map_cons, List.cons.injEq] at hraw
      have lens : rrest.length = rest₂.length := by simpa using congrArg List.length hraw.2.2
      have rows' : VertexRows small.rotation
          (rB :: ((r₀, mergeState left.length g₁ g₂) ::
            List.zipWith (fun r p => (r, p.2)) rrest rest₂).map Prod.fst) := by
        simp only [List.map_cons]
        rw [zip_fst rrest _ lens]
        exact hrRaw.perm (List.Perm.swap _ _ _)
      have members' : ∀ q ∈ (r₀, mergeState left.length g₁ g₂) ::
          List.zipWith (fun r p => (r, p.2)) rrest rest₂, M q.1.length q.2 := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · have hlen : r₀.length = left.length + right.length := by
            simpa using congrArg List.length hraw.1
          rw [hlen]
          exact mem_merge cls hg₁ hg₂
        · exact zip_mem embed rrest rest₂ hraw.2.2 hm₂ q hq
      have step := ih rB _ rows' members'
      have hlenB : rB.length = B.length := by simpa using congrArg List.length hraw.2.1
      rw [← bval_merge well embed hrangeD pairs hraw.1 hraw.2.1 hraw.2.2, hlenB] at step
      have hsel : bval code B int =
          bval code B ((dart :: left, g₁) :: (code.pairing dart :: right, g₂) :: rest₂) := by
        apply bval_congr
        intro c
        rw [((perm₁.trans (perm₂.cons p₁)).map fun p => p.2 (p.1.map c)).prod_eq]
        have e1 := hgv₁ c
        have e2 := hgv₂ c
        simp only [List.map_cons] at e1 e2
        simp only [List.map_cons, List.prod_cons, e1, e2]
      rw [hsel]
      exact step

/-- The boundary statement is preserved by capping. -/
theorem statement_cap (cls : TermClass M) {code : MapCode} (well : code.WellFormed)
    (dart : Fin code.dartCount) (adjacent : code.rotation dart = code.pairing dart)
    (ih : BoundaryStatement M (code.deleteEdge well dart)) : BoundaryStatement M code := by
  intro B int hr hm
  set small := code.deleteEdge well dart
  set embed := code.deleteEdgeDart well dart
  have hrangeD : ∀ a, a ∈ Set.range embed ↔ a ≠ dart ∧ a ≠ code.pairing dart :=
    code.mem_range_deleteEdgeDart well dart
  have pairs := code.deleteEdge_pairing well dart
  have cov := hr.covers dart
  rw [List.flatten_cons, List.mem_append] at cov
  rcases cov with inB | inI
  · obtain ⟨after, rotB⟩ := shape_of_adjacent well adjacent hr inB
    obtain ⟨raw, hraw, hrRaw⟩ := deleteLoop_vertexRows code well dart (between := []) (after := after)
      (hr.rotate_head rotB)
    rcases raw with _ | ⟨r₀, rrest⟩
    · simp at hraw
    simp only [List.map_cons, List.cons.injEq, List.nil_append] at hraw
    have lens : rrest.length = int.length := by simpa using congrArg List.length hraw.2
    have rows' : VertexRows small.rotation
        (r₀ :: (List.zipWith (fun r p => (r, p.2)) rrest int).map Prod.fst) := by
      rw [zip_fst rrest _ lens]; exact hrRaw
    have step := ih r₀ _ rows' (zip_mem embed rrest int hraw.2 hm)
    have hJ := cls.juxt step (cls.congr cls.cup fun l _ => (rfl : _ = cupFn l))
    have hlen : r₀.length = after.length := by simpa using congrArg List.length hraw.1
    have hb : M (dart :: code.pairing dart :: after).length
        (bval code (dart :: code.pairing dart :: after) int) := by
      refine cls.congr (n := (dart :: code.pairing dart :: after).length)
        (by simpa [hlen] using hJ) fun x hx => ?_
      have hx' : x.length = after.length + 2 := by simpa using hx
      obtain ⟨w₁, w₂, hw⟩ := List.length_eq_two.mp (show (x.drop after.length).length = 2 by simp [hx'])
      have hxe : x = x.take after.length ++ [w₁, w₂] := by
        rw [← hw, List.take_append_drop]
      rw [hxe, bval_bloop well embed hrangeD pairs hraw.1 hraw.2,
        List.take_left' (by simp; omega), List.drop_left' (by simp; omega)]
    exact mem_bval_of_rotated cls code rotB _ hb
  · obtain ⟨row₁, hrow₁, in₁⟩ := List.mem_flatten.mp inI
    obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hrow₁
    have perm₁ : int.Perm (p₁ :: int.erase p₁) := List.perm_cons_erase hp₁
    have hrI : VertexRows code.rotation (p₁.1 :: B :: (int.erase p₁).map Prod.fst) := by
      have h := hr.perm ((perm₁.map Prod.fst).cons B)
      simp only [List.map_cons] at h
      exact h.perm (List.Perm.swap _ _ _)
    have hm₁ : ∀ p ∈ int.erase p₁, M p.1.length p.2 := fun p hp => hm p (List.mem_of_mem_erase hp)
    obtain ⟨after, rot₁⟩ := shape_of_adjacent well adjacent hrI in₁
    obtain ⟨g', hg', hgv⟩ := exists_rotated cls (hm p₁ hp₁) rot₁
    obtain ⟨raw, hraw, hrRaw⟩ := deleteLoop_vertexRows code well dart (between := []) (after := after)
      (hrI.rotate_head rot₁)
    rcases raw with _ | ⟨r₀, _ | ⟨rB, rrest⟩⟩
    · simp at hraw
    · simp at hraw
    simp only [List.map_cons, List.cons.injEq, List.nil_append] at hraw
    have lens : rrest.length = (int.erase p₁).length := by simpa using congrArg List.length hraw.2.2
    have hlen : r₀.length = after.length := by simpa using congrArg List.length hraw.1
    have rows' : VertexRows small.rotation
        (rB :: ((r₀, fun l => ∑ z, g' (z :: z :: l)) ::
          List.zipWith (fun r p => (r, p.2)) rrest (int.erase p₁)).map Prod.fst) := by
      simp only [List.map_cons]
      rw [zip_fst rrest _ lens]
      exact hrRaw.perm (List.Perm.swap _ _ _)
    have members' : ∀ q ∈ (r₀, fun l => ∑ z, g' (z :: z :: l)) ::
        List.zipWith (fun r p => (r, p.2)) rrest (int.erase p₁), M q.1.length q.2 := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · have hc := cls.contract (m := 0) (k := after.length) (f := g')
          (by rw [show 0 + 2 + after.length = (dart :: code.pairing dart :: after).length by
                simp; omega]; exact hg')
        rw [hlen]
        exact cls.congr (by simpa using hc) fun l _ => by simp
      · exact zip_mem embed rrest _ hraw.2.2 hm₁ q hq
    have step := ih rB _ rows' members'
    have hlenB : rB.length = B.length := by simpa using congrArg List.length hraw.2.1
    rw [← bval_iloop well embed hrangeD pairs hraw.1 hraw.2.1 hraw.2.2, hlenB] at step
    rw [bval_select code B perm₁ (dart :: code.pairing dart :: after) g' hgv]
    exact step

/-- The boundary statement holds for every code. -/
theorem boundary_statement (cls : TermClass M) {code : MapCode}
    (elim : SymPlGH.Record.Direct.PlanarElimination code) : BoundaryStatement M code := by
  induction elim with
  | empty noDarts => exact statement_empty cls noDarts
  | contract well dart distinct _ ih => exact statement_contract cls well dart distinct ih
  | cap well dart adjacent _ ih => exact statement_cap cls well dart adjacent ih

/-- **The value of a plane network with one boundary row lies in every term class**: for a
planar map whose rows are a boundary row and interior rows carrying members, the value, as a
tensor of the boundary colours in reverse rotation order, is a member. -/
theorem boundaryValue_mem (cls : TermClass M) {code : MapCode} (plane : code.IsPlanar)
    (boundary : List (Fin code.dartCount)) (interior : List (List (Fin code.dartCount) × (List I → K)))
    (rows : VertexRows code.rotation (boundary :: interior.map Prod.fst))
    (members : ∀ p ∈ interior, M p.1.length p.2) :
    M boundary.length (bval code boundary interior) :=
  let ⟨elim⟩ := SymPlGH.Record.Direct.PlanarElimination.exists_of_isPlanar plane
  boundary_statement cls elim boundary interior rows members

end SymPlGH.Geometry
