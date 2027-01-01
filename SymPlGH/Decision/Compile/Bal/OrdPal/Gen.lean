module

public import SymPlGH.Decision.Diagram.Realize

@[expose] public section

attribute [local simp] Function.swap

/-!
# The generators of the parity palette as literal expressions

Section 43 (the parity palette on `A, X`: the balanced products, the unit on `A`, the edge state `vec S`, the
weights `W'(n, j)` of parity `n`, and adjoints, both sorts having their coordinate cups and caps), Section 17
and Section 43 (the primitive states `σ_p = (1 ⊗ p) cup`).

The two sorts are letters `lt false = A` and `lt true = X` of one literal size `q = card Col`, and a
word of sorts is right nested (`Diagram.wT`). The palette is read in the gauge of the odd sort in which all
entries lie in the field of the sheet (`PalData`: the edge `H`, the factor `m` of the product
`X X → A`, the weights `w`). The coordinate duality of each sort is the actual cup (`cupT`): the
identity on `A`, and `H c c` times the identity on `X`.

`unbend`: a state on `zs ++ ys` gives a map from the reversed `zs` to `ys` by caps. Hence the primitive
state `σ_g` of each generator (`sigma`) yields the generator itself as a literal expression
(`gen_litF`), provided the cups have unit coefficients.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Diagram

/-- **The data of the gauged parity palette** on colours `Col`: the edge `H`, the factor `m` of the
product `X X → A` (`conj (H c c)` at a lift) and the weights `w n`. -/
structure PalData (Col : Type) where
  /-- The edge state on `X X`. -/
  H : Col → Col → ℂ
  /-- The factor of the product `X X → A`. -/
  m : Col → ℂ
  /-- The weights. -/
  w : ℕ → Col → ℂ

/-- **The generators of the parity palette** (for Theorem 43.4), before adjoints: the balanced products
`μ_(r,s) : V_r V_s → V_(r+s)`, the unit `η` of `A`, the edge state on `X X`, the weights `W'(n)` on
the sort of parity `n`, and the identities of the two sorts. -/
inductive Gen
  | mu (r s : Bool)
  | eta
  | edge
  | wt (n : ℕ)
  | id (x : Bool)
  deriving DecidableEq

/-- The sort of the parity of `n`. -/
def par (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The sorts of the source. -/
def Gen.src : Gen → List Bool
  | .mu r s => [r, s]
  | .id x => [x]
  | _ => []

/-- The sorts of the target. -/
def Gen.tgt : Gen → List Bool
  | .mu r s => [xor r s]
  | .eta => [false]
  | .edge => [true, true]
  | .wt n => [par n]
  | .id x => [x]

variable {Col : Type} [DecidableEq Col]

/-- **The class tensor of a generator** (targets `y`, sources `x`). -/
def Gen.tens (P : PalData Col) : Gen → List Col → List Col → ℂ
  | .mu r s, [c], [a, b] => if a = c ∧ b = c then (if r && s then P.m c else 1) else 0
  | .eta, [_], [] => 1
  | .edge, [c, d], [] => P.H c d
  | .wt n, [c], [] => P.w n c
  | .id _, [c], [a] => if a = c then 1 else 0
  | _, _, _ => 0

/-- The coefficient of the cup of a sort at a colour. -/
def cw (P : PalData Col) : Bool → Col → ℂ
  | false, _ => 1
  | true, c => P.H c c

/-- The product of the cup coefficients along a list of sorts and colours. -/
def cwL (P : PalData Col) : List Bool → List Col → ℂ
  | s :: ss, c :: cs => cw P s c * cwL P ss cs
  | _, _ => 1

/-- **The cup of a sort**: `cw s c` on the diagonal of `s s`. -/
def cupT (P : PalData Col) (s : Bool) (y _x : List Col) : ℂ :=
  match y with
  | [c, d] => if c = d then cw P s c else 0
  | _ => 0

/-- **The primitive state of a generator** (Theorem 43.4): `σ_g = (1 ⊗ g) cup` on the reversed source
followed by the target. -/
def sigma (P : PalData Col) (g : Gen) (y _x : List Col) : ℂ :=
  g.tens P (y.drop g.src.length) (y.take g.src.length).reverse *
    cwL P g.src (y.take g.src.length).reverse


/-! ### Generators and their adjoints -/

/-- The sorts of the source of a generator (`adj = false`) or of its adjoint (`adj = true`). -/
def Gen.srcA (g : Gen) (adj : Bool) : List Bool := if adj then g.tgt else g.src

/-- The sorts of the target of a generator or of its adjoint. -/
def Gen.tgtA (g : Gen) (adj : Bool) : List Bool := if adj then g.src else g.tgt

/-- The class tensor of a generator or of its adjoint (targets `y`, sources `x`). -/
def Gen.tensA (P : PalData Col) (g : Gen) (adj : Bool) (y x : List Col) : ℂ :=
  if adj then star (g.tens P x y) else g.tens P y x

/-- **The primitive state of a generator or of its adjoint** (Theorem 43.4): `σ = (1 ⊗ p) cup` on the
reversed source followed by the target. -/
def sigmaA (P : PalData Col) (g : Gen) (adj : Bool) (y _x : List Col) : ℂ :=
  g.tensA P adj (y.drop (g.srcA adj).length) (y.take (g.srcA adj).length).reverse *
    cwL P (g.srcA adj) (y.take (g.srcA adj).length).reverse

section Lit

variable {κ Λ : Type} {lt : Bool → Λ ⊕ κ} [Fintype Col] [ColNum Col] [Nonempty Col]
  {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}

local notation "q" => Fintype.card Col

/-- The literal form `LitF` is invariant under rewriting its dimensions by equalities. -/
theorem litF_cast {X Y : Word (Λ ⊕ κ)} {n m n' m' : ℕ} {T : List Col → List Col → ℂ}
    (h : LitF nL base X Y n m T) (hn : n = n') (hm : m = m') : LitF nL base X Y n' m' T := by
  subst hn hm; exact h

/-- Composition with an identity on the right. -/
theorem litF_comp_delta {X Y Z : Word (Λ ⊕ κ)} {n m m' : ℕ} {T : List Col → List Col → ℂ}
    (h : LitF nL base X Y n m T) (hd : LitF nL base Y Z m m' fun (y x : List Col) => deltaL y x) (hm : m = m') :
    LitF nL base X Z n m' T := by
  subst hm
  exact (h.comp hd).congr fun y x hy _ => lsum_delta_left y hy (fun z => T z x)

/-- Composition with an identity on the left. -/
theorem litF_delta_comp {X Y Z : Word (Λ ⊕ κ)} {n n' m : ℕ} {T : List Col → List Col → ℂ}
    (hd : LitF nL base X Y n n' fun (y x : List Col) => deltaL y x) (h : LitF nL base Y Z n' m T) (hn : n = n') :
    LitF nL base X Z n m T := by
  subst hn
  exact (hd.comp h).congr fun y x _ hx => lsum_delta_right x hx (fun z => T y z)

/-- The Kronecker delta of two column lists splits as the product of the deltas of their first `k`
    entries and of the rest. -/
theorem deltaL_take_drop (k : ℕ) (y x : List Col) :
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

/-- The conjugate of the delta `deltaL z y` is `deltaL y z`. -/
theorem star_deltaL' (z y : List Col) : star (deltaL z y) = deltaL y z := by
  simp only [deltaL, eq_comm (a := z)]; split_ifs <;> simp

/-- **Bending the first output letter into the input** with the cap of its sort. -/
theorem bendT (hq : ∀ s, nL (lt s) = q) (P : PalData Col) {s : Bool}
    (hcup : LitF nL base .empty (wT lt [s, s]) 0 2 (cupT P s))
    {xs ys : List Bool} {F : List Col → List Col → ℂ}
    (hf : LitF nL base (wT lt xs) (wT lt (s :: ys)) xs.length (ys.length + 1) F) :
    LitF nL base (wT lt (s :: xs)) (wT lt ys) (xs.length + 1) ys.length fun y x =>
      match x with
      | c :: x' => star (cw P s c) * F (c :: y) x'
      | [] => 0 := by
  have hL : wsize nL (Word.letter (lt s)) = q ^ 1 := by simp [wsize, hq]
  have hY := wsize_wT hq ys
  have h1 := (LitF.id (base := base) hL).tensor hf
  have h2 := (LitF.assoc (base := base) (Col := Col) hL hL hY).adjoint
  have h2' : LitF nL base _ _ _ _ fun (y x : List Col) => deltaL y x := h2.congr fun y x _ _ => star_deltaL' x y
  have hA := litF_comp_delta (litF_cast h1 rfl (by omega)) h2' (by omega)
  have h3a := (LitF.id (base := base) hL).tensor (LitF.runitor (base := base) (Col := Col) hL).adjoint
  have h3a' : LitF nL base _ _ (1 + 1) (1 + (1 + 0)) fun (y x : List Col) => deltaL y x :=
    h3a.congr fun y x _ _ => by rw [star_deltaL', deltaL_take_drop]
  have h3 := litF_delta_comp h3a' (litF_cast hcup.adjoint rfl rfl) rfl
  have h4 := h3.tensor (LitF.id (base := base) hY)
  have h5 := LitF.lunitor (base := base) (Col := Col) hY
  have hB := litF_comp_delta (hA.comp h4) (h5.congr fun _ _ _ _ => rfl) (by omega)
  refine (litF_cast hB (by omega) (by omega)).congr fun y x hy hx => ?_
  obtain ⟨c, x', rfl⟩ : ∃ c x', x = c :: x' := by
    cases x with
    | nil => simp at hx
    | cons c x' => exact ⟨c, x', rfl⟩
  have key : ∀ a b : Col, (lsum ys.length fun z => star (cupT P s [a, b] []) * deltaL y z *
      (deltaL [a] [c] * F (b :: z) x')) = star (cupT P s [a, b] []) * deltaL [a] [c] * F (b :: y) x' := by
    intro a b
    rw [← lsum_delta_left y hy (fun z => star (cupT P s [a, b] []) * deltaL [a] [c] * F (b :: z) x')]
    congr 1; funext z; ring
  rw [show 1 + 1 + ys.length = ys.length + 1 + 1 by omega, lsum_succ]
  simp only [lsum_succ, List.take_succ_cons, List.take_zero, List.drop_zero, List.drop_succ_cons,
    Nat.reduceAdd, key]
  rw [Fintype.sum_eq_single c (fun a ha => by simp [deltaL, ha])]
  rw [Fintype.sum_eq_single c (fun b hb => by simp [cupT, Ne.symm hb])]
  simp [cupT, deltaL]

/-- The colour weight of concatenated sort and colour lists is the product of the weights of the
    parts. -/
theorem cwL_append (P : PalData Col) {ss : List Bool} {cs : List Col} (h : ss.length = cs.length)
    (ss' : List Bool) (cs' : List Col) : cwL P (ss ++ ss') (cs ++ cs') = cwL P ss cs * cwL P ss' cs' := by
  induction ss generalizing cs with
  | nil =>
    rw [List.length_nil, eq_comm, List.length_eq_zero_iff] at h
    subst h; simp [cwL]
  | cons s ss ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.cons_append, cwL, ih (by simpa using h)]
      ring

/-- When the diagonal of `H` is unimodular, every colour weight is unimodular. -/
theorem cwL_unit (P : PalData Col) (hH : ∀ c, star (P.H c c) * P.H c c = 1) :
    ∀ (ss : List Bool) (cs : List Col), star (cwL P ss cs) * cwL P ss cs = 1
  | [], _ => by simp [cwL]
  | _ :: _, [] => by simp [cwL]
  | s :: ss, c :: cs => by
    have h1 : star (cw P s c) * cw P s c = 1 := by
      cases s
      · simp [cw]
      · simpa [cw] using hH c
    have h2 := cwL_unit P hH ss cs
    simp only [cwL, star_mul']
    calc star (cw P s c) * star (cwL P ss cs) * (cw P s c * cwL P ss cs)
        = (star (cw P s c) * cw P s c) * (star (cwL P ss cs) * cwL P ss cs) := by ring
      _ = 1 := by rw [h1, h2, one_mul]

/-- **Unbending a prefix of the output** with the caps of its sorts: a map to `zs ++ ys` gives a map
from the reversed `zs` followed by the input to `ys`. -/
theorem unbend (hq : ∀ s, nL (lt s) = q) (P : PalData Col)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, s]) 0 2 (cupT P s)) :
    ∀ (zs xs ys : List Bool) (F : List Col → List Col → ℂ),
      LitF nL base (wT lt xs) (wT lt (zs ++ ys)) xs.length (zs.length + ys.length) F →
      LitF nL base (wT lt (zs.reverse ++ xs)) (wT lt ys) (zs.length + xs.length) ys.length fun y x =>
        star (cwL P zs.reverse (x.take zs.length)) *
          F ((x.take zs.length).reverse ++ y) (x.drop zs.length)
  | [], xs, ys, F, hf => by
    simp only [List.length_nil, Nat.zero_add, List.nil_append, List.reverse_nil] at hf ⊢
    exact hf.congr fun y x _ _ => by simp [cwL]
  | z :: zs, xs, ys, F, hf => by
    have hb := bendT (lt := lt) hq P (hcup z) (xs := xs) (ys := zs ++ ys)
      (litF_cast hf rfl (by simp; omega))
    have ih := unbend hq P hcup zs (z :: xs) ys _ (litF_cast hb (by simp) (by simp))
    have e : (z :: zs).reverse ++ xs = zs.reverse ++ z :: xs := by simp
    rw [e]
    refine (litF_cast ih (by simp; omega) rfl).congr fun y x _ hx => ?_
    simp only [List.length_cons] at hx
    obtain ⟨A, rest, rfl, hA⟩ : ∃ A rest, x = A ++ rest ∧ A.length = zs.length :=
      ⟨x.take zs.length, x.drop zs.length, (List.take_append_drop _ _).symm, by simp; omega⟩
    obtain ⟨c, B, rfl⟩ : ∃ c B, rest = c :: B := by
      cases rest with
      | nil => simp at hx; omega
      | cons c B => exact ⟨c, B, rfl⟩
    have t1 : (A ++ c :: B).take zs.length = A := by simp [hA]
    have t2 : (A ++ c :: B).drop zs.length = c :: B := by simp [hA]
    have t3 : (A ++ c :: B).take (zs.length + 1) = A ++ [c] := by
      rw [← hA]; simp [List.take_append]
    have t4 : (A ++ c :: B).drop (zs.length + 1) = B := by
      rw [← hA]; simp [List.drop_append]
    simp only [List.length_cons, t1, t2, t3, t4, List.reverse_cons, List.reverse_append,
      List.reverse_nil, List.nil_append, List.cons_append]
    rw [cwL_append P (by simp [hA]) [z] [c]]
    simp only [cwL, mul_one, star_mul']
    ring

/-- **The generators as literal expressions**: if the cups of the two sorts and the primitive states
of the generators are literal expressions and the cups have unit coefficients, every generator is a
literal expression from its source to its target. -/
theorem gen_litF (hq : ∀ s, nL (lt s) = q) (P : PalData Col) (hH : ∀ c, star (P.H c c) * P.H c c = 1)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, s]) 0 2 (cupT P s))
    (hσ : ∀ g : Gen, LitF nL base .empty (wT lt (g.src.reverse ++ g.tgt)) 0
      (g.src.length + g.tgt.length) (sigma P g))
    (g : Gen) : LitF nL base (wT lt g.src) (wT lt g.tgt) g.src.length g.tgt.length (g.tens P) := by
  have h := unbend hq P hcup g.src.reverse [] g.tgt (sigma P g) (litF_cast (hσ g) rfl (by simp))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_nil,
    Nat.add_zero] at h
  refine h.congr fun y x _ hx => ?_
  have hk : (x.reverse ++ y).take g.src.length = x.reverse := by simp [hx]
  have hd : (x.reverse ++ y).drop g.src.length = y := by simp [hx]
  simp only [List.take_of_length_le (le_of_eq hx), sigma, hk, hd,
    List.reverse_reverse]
  calc star (cwL P g.src x) * (g.tens P y x * cwL P g.src x)
      = (star (cwL P g.src x) * cwL P g.src x) * g.tens P y x := by ring
    _ = g.tens P y x := by rw [cwL_unit P hH, one_mul]

/-- **The generators and their adjoints as literal expressions** from their primitive states. -/
theorem gen_litFA (hq : ∀ s, nL (lt s) = q) (P : PalData Col) (hH : ∀ c, star (P.H c c) * P.H c c = 1)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, s]) 0 2 (cupT P s))
    (hσ : ∀ (g : Gen) (adj : Bool), LitF nL base .empty (wT lt ((g.srcA adj).reverse ++ g.tgtA adj)) 0
      ((g.srcA adj).length + (g.tgtA adj).length) (sigmaA P g adj))
    (g : Gen) (adj : Bool) :
    LitF nL base (wT lt (g.srcA adj)) (wT lt (g.tgtA adj)) (g.srcA adj).length (g.tgtA adj).length
      (g.tensA P adj) := by
  have h := unbend hq P hcup (g.srcA adj).reverse [] (g.tgtA adj) (sigmaA P g adj)
    (litF_cast (hσ g adj) rfl (by simp))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_nil,
    Nat.add_zero] at h
  refine h.congr fun y x _ hx => ?_
  have hk : (x.reverse ++ y).take (g.srcA adj).length = x.reverse := by simp [hx]
  have hd : (x.reverse ++ y).drop (g.srcA adj).length = y := by simp [hx]
  simp only [List.take_of_length_le (le_of_eq hx), sigmaA, hk, hd, List.reverse_reverse]
  calc star (cwL P (g.srcA adj) x) * (g.tensA P adj y x * cwL P (g.srcA adj) x)
      = (star (cwL P (g.srcA adj) x) * cwL P (g.srcA adj) x) * g.tensA P adj y x := by ring
    _ = g.tensA P adj y x := by rw [cwL_unit P hH, one_mul]

end Lit

end SymPlGH.Decision.Compile.Bal.OrdPal
