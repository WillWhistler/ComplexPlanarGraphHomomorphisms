module

public import SymPlGH.Decision.Even.Open.Kit
public import SymPlGH.Even.Direct.Seed.SeedEntrance
public import SymPlGH.Even.Direct.DualWordPath
public import SymPlGH.Even.Direct.PassageAlgebra
public import SymPlGH.Even.Direct.Network
public import SymPlGH.Even.Direct.ExprNaturality

/-!
# The entrance coupons of the open reduction and the chain of a vertex

Section 42 (the entrance: strings `W_{s,j}` with their class vectors, junctions `J_j`, vertex coupons
`B_{f,j}` with their decoders, the edge coupon `E`) and Lemma 14.21 (the entrance at a fixed colouring starts
with `B_{f,j}` for `j ≡ m mod h`, whose decoder at colour `x` leaves `f(x) v_{j,x}`; for `m > 1` the carry is
contracted against `J_j`, placing the first output at the next `R → L` incidence and crossing the residual
output past the next corner stem; on the residual word `W` the strip reads `v h^W_{kx} = [k = x] v`; this is
repeated on `m − 1`, leaving the last row directly at its incidence).

The coupons are read at a kit `Kt` (`EntKit`, `VCoupon`) with the equations of test 1 (`EntKit.Laws`,
`VCoupon.Law`): the class vectors are matched to the own passage, a junction splits the class vector of a grade into
the class vectors of grade one and of the preceding grade, a vertex coupon with its decoder at a colour is a multiple
of the class vector of its grade, and the edge coupon pairs the class vectors of grade one of the two shores to a
multiple of `H_{xy}²`.

At a vertex of half-degree `m` the class vector travels from the white corner of the vertex coupon down the chain of
white corners: at each junction it leaves a class vector of grade one and crosses the next black stem on a strip of
the dual of the residual string (`dualStrip`; the strip of the dual word passes the class vector backwards by the mate
law, `transport_dualStrip`). The value of the chain is `c · f(x) · γ(x)^g` times the class vectors of grade one left at
the `m` corners, with every crossed stem reading the colour `x` (`tail_law`, `chain_law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The entrance coupons** at a kit (Theorem 42.1, test 1): the period `N` of the grades, the strings of the two
shores with their class vectors (`cls s j y x`: the class vector of the colour `x` on the string of grade `j`, at the
assignment `y`), the gauges, the junctions (`jn s j` on `W_j ++ W_1^∨ ++ W_{p(j)}^∨`) and the edge coupon (on
`W_{R,1} ++ W_{L,1}`) with its constant. -/
structure EntKit (Kt : OpenKit) where
  N : ℕ
  str : Bool → ℕ → Word
  cls : Bool → ℕ → List ℕ → ℕ → ℂ
  gauge : Bool → ℕ → ℂ
  jn : Bool → ℕ → List ℕ → ℂ
  edge : List ℕ → ℂ
  econst : ℂ

/-- **A vertex coupon** (Theorem 42.1, test 1, `B_{f,j}`): its grade, its decoder, the coupon on
`W_g^∨ ++ Z` (`Z` the input word of the decoder), its constant and its field. -/
structure VCoupon where
  grade : ℕ
  dec : ℕ
  B : List ℕ → ℂ
  const : ℂ
  field : ℕ → ℂ

variable {Kt : OpenKit}

/-- **The equations of the entrance** (Theorem 42.1, test 1, (A)), for the letters `letters` of the kit. -/
structure EntKit.Laws (EK : EntKit Kt) (letters : List ℕ) : Prop where
  npos : 0 < EK.N
  letters : ∀ s j, 1 ≤ j → j ≤ EK.N → ∀ x ∈ EK.str s j, x.1 ∈ letters
  gauge_pow : ∀ s x, x < Kt.q → EK.gauge s x ^ EK.N = 1
  matched : ∀ s j, 1 ≤ j → j ≤ EK.N → ∀ k i, k < Kt.q → i < Kt.q → ∀ y', Valid Kt.dim (EK.str s j) y' →
    sumOver Kt.dim (EK.str s j) (fun y => EK.cls s j y i * wordBlock Kt.q (Kt.pass s) (EK.str s j) k i y y') =
      if k = i then EK.cls s j y' i else 0
  jn : ∀ s j, 1 ≤ j → j ≤ EK.N → ∀ x, x < Kt.q → ∀ w y'', Valid Kt.dim (EK.str s 1) w →
    Valid Kt.dim (EK.str s (predGrade EK.N j)) y'' →
    sumOver Kt.dim (EK.str s j) (fun y => EK.jn s j (y ++ (w.reverse ++ y''.reverse)) * EK.cls s j y x) =
      EK.cls s 1 w x * EK.cls s (predGrade EK.N j) y'' x
  edge : ∀ x y, x < Kt.q → y < Kt.q →
    EK.gauge false x * EK.gauge true y * sumOver Kt.dim (EK.str true 1 ++ EK.str false 1) (fun w =>
      EK.cls true 1 (w.take (EK.str true 1).length) y * EK.cls false 1 (w.drop (EK.str true 1).length) x *
        EK.edge w) = EK.econst * natEntry Kt.H x y ^ 2

/-- **The equation of a vertex coupon of the shore `s`** (Theorem 42.1, test 1: `(1 ⊗ d_x) B_{f,j} = f(x) v_{j,x}`, with
the constant and the gauge of the certificate). -/
def VCoupon.Law (EK : EntKit Kt) (s : Bool) (V : VCoupon) : Prop :=
  1 ≤ V.grade ∧ V.grade ≤ EK.N ∧ ∀ x, x < Kt.q → ∀ t, Valid Kt.dim (EK.str s V.grade) t →
    sumOver Kt.dim (Kt.decWord s V.dec) (fun z => V.B (t.reverse ++ z) * Kt.decEntry s V.dec x z) =
      V.const * V.field x * EK.gauge s x ^ V.grade * EK.cls s V.grade t x

/-! ### The strip of a dual string -/

/-- **The strip of the dual of the string of grade `j`** on a stem, at the colour `p` of the vertex and the colour `i`
of the corner, read on the assignments `A` of its first side (the string) and `B` of its second side (the dual string):
the tensor of `CTree.strip (dualWord W) a b (leaf k)` at the colour `i` of `k`. -/
def EntKit.dualStrip (EK : EntKit Kt) (s : Bool) (j p i : ℕ) (A B : List ℕ) : ℂ :=
  wordBlock Kt.q (Kt.pass s) (WordNode.dualWord (EK.str s j)) p i A.reverse B

/-- **The strip of a dual string passes the class vector backwards** (Lemma 14.21: on the residual word `W` the strip
reads `v h^W_{kx} = [k = x] v`, with the mate of every letter): summed over its second side against the class vector
of the vertex colour, the strip leaves the class vector on its first side and reads the colour of the vertex at the
corner. -/
theorem transport_dualStrip (EK : EntKit Kt) {letters : List ℕ} (laws : EK.Laws letters)
    (mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (s : Bool) {j : ℕ} (hj₁ : 1 ≤ j) (hj : j ≤ EK.N) {p i : ℕ} (hp : p < Kt.q) (hi : i < Kt.q) {A : List ℕ}
    (hA : Valid Kt.dim (EK.str s j) A) :
    sumOver Kt.dim (WordNode.dualWord (EK.str s j)) (fun B => EK.cls s j B.reverse p * EK.dualStrip s j p i A B) =
      if i = p then EK.cls s j A p else 0 := by
  rw [SymPlGH.Record.Direct.sumOver_dualWord]
  have key : ∀ y, Valid Kt.dim (EK.str s j) y →
      EK.cls s j y.reverse.reverse p * EK.dualStrip s j p i A y.reverse =
        EK.cls s j y p * wordBlock Kt.q (Kt.pass s) (EK.str s j) i p y A := by
    intro y hy
    rw [List.reverse_reverse]
    congr 1
    unfold EntKit.dualStrip
    have := wordBlock_dualWord Kt.q (Kt.pass s) (EK.str s j)
      (fun x hx j' i' a b => mate s x (laws.letters s j hj₁ hj x hx) j' i' a b) p i A y hp hi
      hA.length_eq.symm hy.length_eq.symm
    exact this
  rw [sumOver_congr Kt.dim _ key]
  exact laws.matched s j hj₁ hj i p hi hp A hA

/-! ### The chain of a vertex -/

variable (EK : EntKit Kt) (s : Bool) (p : ℕ)

/-- **The tail of the chain below the white corner `j`** (`1 ≤ j`), read on the assignment `y` of the string arriving
at that corner: at the corner `1` the arriving string is left at its incidence (`ws 1`); at a higher corner the
junction of its grade leaves a class vector of grade one at its incidence (`ws j`) and sends the residual string
across the stem `j - 1` (the corner colour `cs (j - 1)`) to the corner below. -/
def tailVal (ws : ℕ → List ℕ) (cs : ℕ → ℕ) (gr : ℕ → ℕ) : ℕ → List ℕ → ℂ
  | 0, _ => 0
  | 1, y => if ws 1 = y then 1 else 0
  | j + 2, y =>
      sumOver Kt.dim (WordNode.dualWord (EK.str s (gr (j + 1)))) fun b =>
        sumOver Kt.dim (EK.str s (gr (j + 1))) fun a =>
          EK.jn s (gr (j + 2)) (y ++ ((ws (j + 2)).reverse ++ b)) * EK.dualStrip s (gr (j + 1)) p (cs (j + 1)) a b *
            tailVal ws cs gr (j + 1) a

/-- **The grades of a chain**: the grade of every corner is the predecessor of the grade of the corner above, between
`1` and `N`, the grade of the lowest corner `1`. -/
structure ChainGrades (N : ℕ) (gr : ℕ → ℕ) (m : ℕ) : Prop where
  bottom : gr 1 = 1
  step : ∀ j, 1 ≤ j → j < m → gr j = predGrade N (gr (j + 1))
  range : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ gr j ∧ gr j ≤ N

/-- **The law of the tail** (Section 14): against the class vector of the vertex colour on its string, the tail below
the corner `j` leaves the class vectors of grade one at the corners `1, …, j`, every crossed stem reading the colour
of the vertex. -/
theorem tail_law {letters : List ℕ} (laws : EK.Laws letters)
    (mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hp : p < Kt.q) (ws : ℕ → List ℕ) (cs : ℕ → ℕ) (gr : ℕ → ℕ) {m : ℕ} (hg : ChainGrades EK.N gr m)
    (hws : ∀ j, Valid Kt.dim (EK.str s 1) (ws j)) (hcs : ∀ j, cs j < Kt.q) :
    ∀ j, 1 ≤ j → j ≤ m →
      sumOver Kt.dim (EK.str s (gr j)) (fun y => EK.cls s (gr j) y p * tailVal EK s p ws cs gr j y) =
        ((List.range j).map fun i => EK.cls s 1 (ws (i + 1)) p).prod *
          ((List.range (j - 1)).map fun i => if cs (i + 1) = p then (1 : ℂ) else 0).prod
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => by
      simp only [tailVal, List.range_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Nat.sub_self, List.range_zero, zero_add]
      rw [hg.bottom]
      have := MagicBlocks.sumOver_delta Kt.dim (EK.str s 1) (ws 1) (hws 1) fun y => EK.cls s 1 y p
      rw [← this]
      exact sumOver_congr Kt.dim _ fun y _ => by ring
  | j + 2, _, hjm => by
      have ih := tail_law laws mate hp ws cs gr hg hws hcs (j + 1) (by omega) (by omega)
      have hstep := hg.step (j + 1) (by omega) (by omega)
      obtain ⟨hr₁, hr₂⟩ := hg.range (j + 2) (by omega) (by omega)
      obtain ⟨hs₁, hs₂⟩ := hg.range (j + 1) (by omega) (by omega)
      simp only [tailVal]
      -- move the class vector inside the two sums and apply the junction
      have e₁ : ∀ y, EK.cls s (gr (j + 2)) y p *
          sumOver Kt.dim (WordNode.dualWord (EK.str s (gr (j + 1)))) (fun b =>
            sumOver Kt.dim (EK.str s (gr (j + 1))) fun a =>
              EK.jn s (gr (j + 2)) (y ++ ((ws (j + 2)).reverse ++ b)) *
                EK.dualStrip s (gr (j + 1)) p (cs (j + 1)) a b * tailVal EK s p ws cs gr (j + 1) a) =
          sumOver Kt.dim (WordNode.dualWord (EK.str s (gr (j + 1)))) (fun b =>
            sumOver Kt.dim (EK.str s (gr (j + 1))) fun a =>
              (EK.jn s (gr (j + 2)) (y ++ ((ws (j + 2)).reverse ++ b)) * EK.cls s (gr (j + 2)) y p) *
                (EK.dualStrip s (gr (j + 1)) p (cs (j + 1)) a b * tailVal EK s p ws cs gr (j + 1) a)) := by
        intro y
        rw [← sumOver_mul_left]
        refine sumOver_congr Kt.dim _ fun b _ => ?_
        rw [← sumOver_mul_left]
        exact sumOver_congr Kt.dim _ fun a _ => by ring
      simp only [e₁]
      rw [sumOver_comm]
      have e₂ : ∀ b, Valid Kt.dim (WordNode.dualWord (EK.str s (gr (j + 1)))) b →
          sumOver Kt.dim (EK.str s (gr (j + 2))) (fun y =>
            sumOver Kt.dim (EK.str s (gr (j + 1))) fun a =>
              (EK.jn s (gr (j + 2)) (y ++ ((ws (j + 2)).reverse ++ b)) * EK.cls s (gr (j + 2)) y p) *
                (EK.dualStrip s (gr (j + 1)) p (cs (j + 1)) a b * tailVal EK s p ws cs gr (j + 1) a)) =
            EK.cls s 1 (ws (j + 2)) p * EK.cls s (gr (j + 1)) b.reverse p *
              sumOver Kt.dim (EK.str s (gr (j + 1))) (fun a =>
                EK.dualStrip s (gr (j + 1)) p (cs (j + 1)) a b * tailVal EK s p ws cs gr (j + 1) a) := by
        intro b hb
        rw [sumOver_comm]
        rw [← sumOver_mul_left]
        refine sumOver_congr Kt.dim _ fun a _ => ?_
        rw [sumOver_mul_right_word]
        have hb' : Valid Kt.dim (EK.str s (predGrade EK.N (gr (j + 2)))) b.reverse := by
          rw [← hstep]
          have := valid_dualWord_reverse hb
          rwa [dualWord_dualWord] at this
        have hj := laws.jn s (gr (j + 2)) hr₁ hr₂ p hp (ws (j + 2)) b.reverse (hws (j + 2)) hb'
        rw [List.reverse_reverse, ← hstep] at hj
        rw [hj]
      rw [sumOver_congr Kt.dim _ e₂]
      -- the strip passes the class vector to the corner below
      have e₃ : sumOver Kt.dim (WordNode.dualWord (EK.str s (gr (j + 1)))) (fun b =>
            EK.cls s 1 (ws (j + 2)) p * EK.cls s (gr (j + 1)) b.reverse p *
              sumOver Kt.dim (EK.str s (gr (j + 1))) fun a =>
                EK.dualStrip s (gr (j + 1)) p (cs (j + 1)) a b * tailVal EK s p ws cs gr (j + 1) a) =
          EK.cls s 1 (ws (j + 2)) p * (if cs (j + 1) = p then 1 else 0) *
            sumOver Kt.dim (EK.str s (gr (j + 1))) (fun a => EK.cls s (gr (j + 1)) a p *
              tailVal EK s p ws cs gr (j + 1) a) := by
        have e : ∀ b, EK.cls s 1 (ws (j + 2)) p * EK.cls s (gr (j + 1)) b.reverse p *
            sumOver Kt.dim (EK.str s (gr (j + 1))) (fun a =>
              EK.dualStrip s (gr (j + 1)) p (cs (j + 1)) a b * tailVal EK s p ws cs gr (j + 1) a) =
            EK.cls s 1 (ws (j + 2)) p * sumOver Kt.dim (EK.str s (gr (j + 1))) (fun a =>
              (EK.cls s (gr (j + 1)) b.reverse p * EK.dualStrip s (gr (j + 1)) p (cs (j + 1)) a b) *
                tailVal EK s p ws cs gr (j + 1) a) := by
          intro b
          rw [mul_assoc, ← sumOver_mul_left]
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
          exact sumOver_congr Kt.dim _ fun a _ => by ring
        simp only [e]
        rw [sumOver_mul_left, sumOver_comm]
        have e' : ∀ a, Valid Kt.dim (EK.str s (gr (j + 1))) a →
            sumOver Kt.dim (WordNode.dualWord (EK.str s (gr (j + 1)))) (fun b =>
              (EK.cls s (gr (j + 1)) b.reverse p * EK.dualStrip s (gr (j + 1)) p (cs (j + 1)) a b) *
                tailVal EK s p ws cs gr (j + 1) a) =
              (if cs (j + 1) = p then 1 else 0) * (EK.cls s (gr (j + 1)) a p * tailVal EK s p ws cs gr (j + 1) a) := by
          intro a ha
          rw [sumOver_mul_right_word, transport_dualStrip EK laws mate s hs₁ hs₂ hp (hcs (j + 1)) ha]
          split_ifs <;> ring
        rw [sumOver_congr Kt.dim _ e', sumOver_mul_left]
        ring
      have h₁ : j + 2 - 1 = j + 1 := by omega
      have h₂ : j + 1 - 1 = j := by omega
      rw [h₂] at ih
      rw [e₃, ih, h₁]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
      ring

/-- **The chain of a vertex** (Lemma 14.21, from `B_{f,j}` down by induction on `m`): the decoder of the vertex
coupon at the colour `p` of the vertex, the coupon on the string of its grade and the tail below the top corner `m`. -/
def chainVal (V : VCoupon) (ws : ℕ → List ℕ) (cs : ℕ → ℕ) (gr : ℕ → ℕ) (m : ℕ) : ℂ :=
  sumOver Kt.dim (Kt.decWord s V.dec) fun z => Kt.decEntry s V.dec p z *
    sumOver Kt.dim (EK.str s V.grade) fun t => V.B (t.reverse ++ z) * tailVal EK s p ws cs gr m t

/-- **The law of the chain** (Lemma 14.21: its decoder at colour `x` leaves `f(x) v_{j,x}`, also at the
wrap from `1` to `h`): the chain of a vertex is `c · f(p) · γ(p)^g` times the class vectors of grade one
left at its `m` corners, every crossed stem reading the colour `p` of the vertex. -/
theorem chain_law {letters : List ℕ} (laws : EK.Laws letters)
    (mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hp : p < Kt.q) (V : VCoupon) (hV : V.Law EK s) (ws : ℕ → List ℕ) (cs : ℕ → ℕ) (gr : ℕ → ℕ) {m : ℕ}
    (hm : 1 ≤ m) (hg : ChainGrades EK.N gr m) (htop : gr m = V.grade)
    (hws : ∀ j, Valid Kt.dim (EK.str s 1) (ws j)) (hcs : ∀ j, cs j < Kt.q) :
    chainVal EK s p V ws cs gr m = V.const * V.field p * EK.gauge s p ^ V.grade *
      (((List.range m).map fun i => EK.cls s 1 (ws (i + 1)) p).prod *
        ((List.range (m - 1)).map fun i => if cs (i + 1) = p then (1 : ℂ) else 0).prod) := by
  unfold chainVal
  have e₁ : ∀ z, Kt.decEntry s V.dec p z *
      sumOver Kt.dim (EK.str s V.grade) (fun t => V.B (t.reverse ++ z) * tailVal EK s p ws cs gr m t) =
      sumOver Kt.dim (EK.str s V.grade) (fun t =>
        (V.B (t.reverse ++ z) * Kt.decEntry s V.dec p z) * tailVal EK s p ws cs gr m t) := by
    intro z
    rw [← sumOver_mul_left]
    exact sumOver_congr Kt.dim _ fun t _ => by ring
  simp only [e₁]
  rw [sumOver_comm]
  have e₂ : ∀ t, Valid Kt.dim (EK.str s V.grade) t →
      sumOver Kt.dim (Kt.decWord s V.dec) (fun z =>
        (V.B (t.reverse ++ z) * Kt.decEntry s V.dec p z) * tailVal EK s p ws cs gr m t) =
      V.const * V.field p * EK.gauge s p ^ V.grade * (EK.cls s V.grade t p * tailVal EK s p ws cs gr m t) := by
    intro t ht
    rw [sumOver_mul_right_word, hV.2.2 p hp t ht]
    ring
  rw [sumOver_congr Kt.dim _ e₂, sumOver_mul_left]
  congr 1
  have := tail_law EK s p laws mate hp ws cs gr hg hws hcs m hm le_rfl
  rw [htop] at this
  exact this

end SymPlGH.Decision.Even.Open
