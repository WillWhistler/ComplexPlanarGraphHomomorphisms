module

public import SymPlGH.Paper.Section14RecordKitRoute

/-!
# The boxes of the entrance at the matrix of the datum (Lemma 14.21)

The diagram of an instance (Lemma 14.21) is built from the boxes of the entrance of the wire system of Lemma 14.13:
the class vectors `v_{j,x}` on the class wires `W_{s,j}`, the boxes `J_j` with
`J_j(v_{j,x}) = v_{1,x} ⊗ v_{p(j),x}` (E2), the box of an edge with `γ_L(x) γ_R(y) ⟨v_{1,y} ⊗ v_{1,x}, E⟩ = e C(x,y)²`
(E4), and for every vertex state of a side the box `B_f` whose readout leaves `c f(x) γ(x)^j v_{j,x}` (E3); the class
vectors are matched to the passage of their own colour (E1). They are read here on the wire types of the kit
(`routeEntKit`, `routeVCoupon`), from the entrance coupons of the table, and `routeEntKit_laws`, `routeVCoupon_law`
prove (E1) to (E4).

Lemma 14.21, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-! ## Indices of one wire type -/

theorem sum_block {M : Type} [AddCommMonoid M] {B : KitBlocks X} {b : ℕ} {W : Word} (h : B.wl b = W)
    (F : List ℕ → M) :
    ∑ c : Fin ((kit B).dim b), F (unflat (dimsOf (routeLetters X).dim W) c.val) = sumOver (routeLetters X).dim W F := by
  have key : ∀ W', W' = W →
      ∑ c : Fin (dimsOf (routeLetters X).dim W').prod, F (unflat (dimsOf (routeLetters X).dim W) c.val) =
        sumOver (routeLetters X).dim W F := by
    intro W' hW
    rw [hW]
    exact sum_unflat_eq_sumOver W F
  exact key _ h

theorem block_lt {B : KitBlocks X} {b : ℕ} {W : Word} (h : B.wl b = W) {m : ℕ} (hm : m < (kit B).dim b) :
    m < (dimsOf (routeLetters X).dim W).prod := by
  have hm' : m < (dimsOf (routeLetters X).dim (B.wl b)).prod := hm
  rwa [h] at hm'

theorem pass_block {B : KitBlocks X} {b : ℕ} {W : Word} (h : B.wl b = W) (s : Bool) (j i m m' : ℕ) :
    (kit B).pass s (b, false) j i m m' = (routeLetters X).K.complexEmbedding
      (wordBlock (𝕋).q ((routeLetters X).pass s) W j i (unflat (dimsOf (routeLetters X).dim W) m)
        (unflat (dimsOf (routeLetters X).dim W) m')) := by
  simp only [kit, wholeBlocks, Bool.false_eq_true, ↓reduceIte]
  rw [h, map_wordBlock]
  rfl

theorem alphabet_coupon_decoder {s : Bool} {l : ℕ} (hl : l ∈ (𝕋).decoders s) :
    (𝕋).alphabet.coupon l = (𝕋).old.coupon l := by
  obtain ⟨-, h₁, h₂, h₃, h₄, h₅⟩ := (𝕋).decodersApart s l hl
  funext U V o i
  simp [ReplayTable.alphabet, physicalAlphabet, h₁, h₂, h₃, h₄, h₅]

theorem natEntry_kit (B : KitBlocks X) (x y : ℕ) :
    natEntry (kit B).H x y = (routeLetters X).K.complexEmbedding (natEntry (𝕋).H x y) := by
  unfold natEntry
  by_cases h : x < (𝕋).q ∧ y < (𝕋).q
  · rw [dif_pos (show x < (kit B).q ∧ y < (kit B).q from h), dif_pos h]; rfl
  · rw [dif_neg (show ¬(x < (kit B).q ∧ y < (kit B).q) from h), dif_neg h, map_zero]

theorem str_one_le : 1 ≤ (routeEnt X).N := (routeEnt X).N_pos

/-! ## The entrance -/

variable (X)

/-- **The boxes of the entrance on the wire types of the kit** (Lemma 14.21): the class wires `W_{s,j}` as one wire
type each, the class vectors, the gauges, the boxes `J_j`, the box of an edge and its constant, read in `ℂ`. -/
def routeEntKit : EntKit (kit (routeBlocks X)) where
  N := (routeEnt X).N
  str s j := [(strBlock s j, false)]
  cls s j y x := (routeLetters X).K.complexEmbedding
    ((routeEnt X).vec s j x (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s j)) (y.headD 0)))
  gauge s x := (routeLetters X).K.complexEmbedding ((routeEnt X).gauge s x)
  jn s j l := (routeLetters X).K.complexEmbedding (((routeEnt X).jn s j).eval (𝕋).alphabet (routeEnt X).fixedWords
    (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s j)) (l.headD 0) ++
      ((unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s 1)) ((l.drop 1).headD 0)).reverse ++
        (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s (predGrade (routeEnt X).N j)))
          ((l.drop 2).headD 0)).reverse)) [])
  edge w := (routeLetters X).K.complexEmbedding ((routeEnt X).edge.eval (𝕋).alphabet (routeEnt X).fixedWords
    (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str true 1)) (w.headD 0) ++
      unflat (dimsOf (routeLetters X).dim ((routeEnt X).str false 1)) ((w.drop 1).headD 0)) [])
  econst := (routeLetters X).K.complexEmbedding ((routeLetters X).ι (routeEnt X).econst)

/-- **The box `B_f` of a vertex state** `n` of the side `s` (Lemma 14.21, (E3)): its grade, its readout, the box on
`W_g^∨ Z_f`, its constant and its field, read in `ℂ`. -/
def routeVCoupon (s : Bool) (n : ℕ) : VCoupon where
  grade := (routeEnt X).grade s n
  dec := 2 * n
  B l := (routeLetters X).K.complexEmbedding (((routeEnt X).vnode s n).eval (𝕋).alphabet (routeEnt X).fixedWords
    ((unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s ((routeEnt X).grade s n))) (l.headD 0)).reverse ++
      (unflat (dimsOf (routeLetters X).dim ((routeEnt X).zword s n)) ((l.drop 1).headD 0)).reverse) [])
  const := (routeLetters X).K.complexEmbedding ((routeLetters X).ι ((routeEnt X).vconst s n))
  field x := (routeLetters X).K.complexEmbedding ((routeLetters X).ι (routeEntField X s n x))

variable {X}

theorem valid_str {s : Bool} {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ (routeEnt X).N) {y : List ℕ}
    (vy : Valid (kit (routeBlocks X)).dim [(strBlock s j, false)] y) :
    ∃ y₀, y = [y₀] ∧ Valid (𝕋).alphabet.dim ((routeEnt X).str s j)
      (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s j)) y₀) := by
  obtain ⟨y₀, rfl, hy⟩ := valid_single vy
  exact ⟨y₀, rfl, (𝕋).valid_alphabet_of_old ((routeEnt X).strOld s j)
    (valid_unflat (block_lt (B := routeBlocks X) (routeWl_str h₁ h₂) hy))⟩

/-- **The identities of the entrance** (Lemma 14.21, (E1), (E2), (E4)). -/
theorem routeEntKit_laws : (routeEntKit X).Laws (routeBlocks X).letters where
  npos := (routeEnt X).N_pos
  letters s j hj₁ hj x hx := by
    simp only [routeEntKit, List.mem_singleton] at hx
    subst hx
    have hs := Bool.toNat_le s
    have hj' : j ≤ (routeEnt X).N := hj
    have : (routeEnt X).N ≤ routeBound X := by simp only [routeBound]; omega
    refine (routeBlocks X).mem_letters.2 ⟨by simp only [routeBlocks, strBlock]; omega, ?_⟩
    show routeWl X (strBlock s j) ≠ []
    rw [routeWl_str hj₁ hj']
    exact routeEnt_str_ne X hj₁ hj'
  gauge_pow s x hx := by
    show (routeLetters X).K.complexEmbedding ((routeEnt X).gauge s x) ^ (routeEnt X).N = 1
    rw [← map_pow, (routeEnt X).gauge_pow s x hx, map_one]
  matched s j h₁ h₂ k i hk hi y' vy' := by
    obtain ⟨y₀, rfl, vy₀⟩ := valid_str h₁ h₂ vy'
    have hw := routeWl_str (X := X) (s := s) h₁ h₂
    show sumOver (kit (routeBlocks X)).dim [(strBlock s j, false)] _ = _
    rw [sumOver_single]
    have e : ∀ c : Fin ((kit (routeBlocks X)).dim (strBlock s j)),
        (routeEntKit X).cls s j [c.val] i *
            wordBlock (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass s) [(strBlock s j, false)] k i [c.val] [y₀] =
          (routeLetters X).K.complexEmbedding
            ((fun y => (routeEnt X).vec s j i y * wordBlock (𝕋).q ((routeLetters X).pass s) ((routeEnt X).str s j) k i y
              (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s j)) y₀))
              (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s j)) c.val)) := by
      intro c
      generalize c.val = m
      rw [wordBlock_single (kit (routeBlocks X)).q _ _ hk, pass_block (B := routeBlocks X) hw]
      exact (map_mul _ _ _).symm
    refine (Finset.sum_congr rfl fun c _ => e c).trans ?_
    rw [← map_sum, sum_block (M := (routeLetters X).K.K) (B := routeBlocks X) hw
      (fun y => (routeEnt X).vec s j i y * wordBlock (𝕋).q ((routeLetters X).pass s) ((routeEnt X).str s j) k i y
              (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s j)) y₀))]
    have m := (routeEnt X).matched s j h₁ h₂ i k hi hk _ vy₀
    rw [(𝕋).sumOver_old_dim _ ((routeEnt X).strOld s j)] at m
    refine (congrArg (routeLetters X).K.complexEmbedding m).trans ?_
    by_cases h : k = i
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, map_zero]
  jn s j h₁ h₂ x hx w y'' vw vy'' := by
    have hp₁ := predGrade_pos (routeEnt X).N j (routeEnt X).N_pos h₁
    have hp₂ := predGrade_le (routeEnt X).N j h₂
    obtain ⟨w₀, rfl, vw₀⟩ := valid_str le_rfl str_one_le vw
    obtain ⟨y₂, rfl, vy₂⟩ := valid_str hp₁ hp₂ vy''
    have hw := routeWl_str (X := X) (s := s) h₁ h₂
    show sumOver (kit (routeBlocks X)).dim [(strBlock s j, false)] _ = _
    rw [sumOver_single]
    have e : ∀ c : Fin ((kit (routeBlocks X)).dim (strBlock s j)),
        (routeEntKit X).jn s j ([c.val] ++ ([w₀].reverse ++ [y₂].reverse)) * (routeEntKit X).cls s j [c.val] x =
          (routeLetters X).K.complexEmbedding
            ((fun y => ((routeEnt X).jn s j).eval (𝕋).alphabet (routeEnt X).fixedWords
                (y ++ ((unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s 1)) w₀).reverse ++
                  (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s (predGrade (routeEnt X).N j))) y₂).reverse))
                [] * (routeEnt X).vec s j x y)
              (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s j)) c.val)) := by
      intro c
      generalize c.val = m
      exact (map_mul _ _ _).symm
    refine (Finset.sum_congr rfl fun c _ => e c).trans ?_
    rw [← map_sum, sum_block (M := (routeLetters X).K.K) (B := routeBlocks X) hw
      (fun y => ((routeEnt X).jn s j).eval (𝕋).alphabet (routeEnt X).fixedWords
                (y ++ ((unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s 1)) w₀).reverse ++
                  (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s (predGrade (routeEnt X).N j))) y₂).reverse))
                [] * (routeEnt X).vec s j x y)]
    have m := (routeEnt X).jnValue s j h₁ h₂ x hx _ _ vw₀ vy₂
    rw [(𝕋).sumOver_old_dim _ ((routeEnt X).strOld s j)] at m
    refine (congrArg (routeLetters X).K.complexEmbedding m).trans ?_
    rw [map_mul]
    rfl
  edge x y hx hy := by
    have hR : (routeBlocks X).wl (strBlock true 1) = (routeEnt X).str true 1 :=
      routeWl_str (X := X) (s := true) le_rfl str_one_le
    have hL : (routeBlocks X).wl (strBlock false 1) = (routeEnt X).str false 1 :=
      routeWl_str (X := X) (s := false) le_rfl str_one_le
    have m := (routeEnt X).edgeValue x y hx hy
    simp only [(𝕋).sumOver_old_dim _ ((routeEnt X).strOld true 1),
      (𝕋).sumOver_old_dim _ ((routeEnt X).strOld false 1)] at m
    have m' := congrArg (routeLetters X).K.complexEmbedding m
    simp only [map_mul, map_pow, map_sumOver] at m'
    have inner : ∀ c : Fin ((kit (routeBlocks X)).dim (strBlock true 1)),
        (∑ c' : Fin ((kit (routeBlocks X)).dim (strBlock false 1)),
          (routeEntKit X).cls true 1 (([c.val, c'.val] : List ℕ).take ((routeEntKit X).str true 1).length) y *
            (routeEntKit X).cls false 1 (([c.val, c'.val] : List ℕ).drop ((routeEntKit X).str true 1).length) x *
            (routeEntKit X).edge [c.val, c'.val]) =
        (fun w => sumOver (routeLetters X).dim ((routeEnt X).str false 1) fun w' =>
          (routeLetters X).K.complexEmbedding ((routeEnt X).vec true 1 y w) *
            (routeLetters X).K.complexEmbedding
              ((routeEnt X).edge.eval (𝕋).alphabet (routeEnt X).fixedWords (w ++ w') []) *
            (routeLetters X).K.complexEmbedding ((routeEnt X).vec false 1 x w'))
          (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str true 1)) c.val) := by
      intro c
      refine Eq.trans ?_ (sum_block (B := routeBlocks X) hL (fun w' =>
          (routeLetters X).K.complexEmbedding ((routeEnt X).vec true 1 y
            (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str true 1)) c.val)) *
            (routeLetters X).K.complexEmbedding
              ((routeEnt X).edge.eval (𝕋).alphabet (routeEnt X).fixedWords
                (unflat (dimsOf (routeLetters X).dim ((routeEnt X).str true 1)) c.val ++ w') []) *
            (routeLetters X).K.complexEmbedding ((routeEnt X).vec false 1 x w')))
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [routeEntKit, List.length_singleton, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.headD_cons]
      ring
    show _ * _ * sumOver (kit (routeBlocks X)).dim [(strBlock true 1, false), (strBlock false 1, false)] _ = _
    simp only [sumOver]
    rw [show (∑ c : Fin ((kit (routeBlocks X)).dim (strBlock true 1)), ∑ c' : Fin ((kit (routeBlocks X)).dim
        (strBlock false 1)), (routeEntKit X).cls true 1 (([c.val, c'.val] : List ℕ).take
          ((routeEntKit X).str true 1).length) y *
          (routeEntKit X).cls false 1 (([c.val, c'.val] : List ℕ).drop ((routeEntKit X).str true 1).length) x *
          (routeEntKit X).edge [c.val, c'.val]) = sumOver (routeLetters X).dim ((routeEnt X).str true 1) (fun w =>
          sumOver (routeLetters X).dim ((routeEnt X).str false 1) fun w' =>
          (routeLetters X).K.complexEmbedding ((routeEnt X).vec true 1 y w) *
            (routeLetters X).K.complexEmbedding
              ((routeEnt X).edge.eval (𝕋).alphabet (routeEnt X).fixedWords (w ++ w') []) *
            (routeLetters X).K.complexEmbedding ((routeEnt X).vec false 1 x w')) from
      (Finset.sum_congr rfl fun c _ => inner c).trans (sum_block (B := routeBlocks X) hR (fun w =>
          sumOver (routeLetters X).dim ((routeEnt X).str false 1) fun w' =>
          (routeLetters X).K.complexEmbedding ((routeEnt X).vec true 1 y w) *
            (routeLetters X).K.complexEmbedding
              ((routeEnt X).edge.eval (𝕋).alphabet (routeEnt X).fixedWords (w ++ w') []) *
            (routeLetters X).K.complexEmbedding ((routeEnt X).vec false 1 x w')))]
    refine Eq.trans ?_ (m'.trans ?_)
    · rfl
    · rw [natEntry_kit, (routeEnt X).hadamard x y hx hy]
      rfl

/-- **The identity of the box `B_f` of a vertex state** (Lemma 14.21, (E3)): its readout at the colour `x` leaves
`c f(x) γ(x)^j v_{j,x}`. -/
theorem routeVCoupon_law {s : Bool} {n : ℕ} (hn : n < (routeEnt X).fieldCount s) :
    (routeVCoupon X s n).Law (routeEntKit X) s := by
  refine ⟨(routeEnt X).grade_pos s n, (routeEnt X).grade_le s n, fun x hx t vt => ?_⟩
  obtain ⟨t₀, rfl, vt₀⟩ := valid_str ((routeEnt X).grade_pos s n) ((routeEnt X).grade_le s n) vt
  have hb : (routeBlocks X).block s (2 * n) = zBlock s n := by
    show (if 2 * n % 2 = 0 then _ else _) = _
    rw [if_pos (by omega), show 2 * n / 2 = n by omega]
  have hl : (routeBlocks X).label s (2 * n) = (routeEnt X).dec s n := by
    show (if 2 * n % 2 = 0 then _ else _) = _
    rw [if_pos (by omega), show 2 * n / 2 = n by omega]
  have hz : (routeBlocks X).wl (zBlock s n) = (routeEnt X).zword s n := routeWl_z (X := X) hn
  show sumOver (kit (routeBlocks X)).dim [((routeBlocks X).block s (2 * n), true)] _ = _
  rw [hb, sumOver_single]
  have e : ∀ c : Fin ((kit (routeBlocks X)).dim (zBlock s n)),
      (routeVCoupon X s n).B ([t₀].reverse ++ [c.val]) * (kit (routeBlocks X)).decEntry s (2 * n) x [c.val] =
        (routeLetters X).K.complexEmbedding
          ((fun z => ((routeEnt X).vnode s n).eval (𝕋).alphabet (routeEnt X).fixedWords
              ((unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s ((routeEnt X).grade s n))) t₀).reverse ++
                z.reverse) [] *
              (𝕋).old.coupon ((routeEnt X).dec s n) [] ((routeEnt X).zword s n ++
                [((if s then (𝕋).L.strandR else (𝕋).L.strandL), false)]) (z ++ [x]) [])
            (unflat (dimsOf (routeLetters X).dim ((routeEnt X).zword s n)) c.val)) := by
    intro c
    generalize c.val = m
    rw [decEntry_eq, hb, hl, hz]
    exact (map_mul _ _ _).symm
  refine (Finset.sum_congr rfl fun c _ => e c).trans ?_
  rw [← map_sum, sum_block (M := (routeLetters X).K.K) (B := routeBlocks X) hz
    (fun z => ((routeEnt X).vnode s n).eval (𝕋).alphabet (routeEnt X).fixedWords
              ((unflat (dimsOf (routeLetters X).dim ((routeEnt X).str s ((routeEnt X).grade s n))) t₀).reverse ++
                z.reverse) [] *
              (𝕋).old.coupon ((routeEnt X).dec s n) [] ((routeEnt X).zword s n ++
                [((if s then (𝕋).L.strandR else (𝕋).L.strandL), false)]) (z ++ [x]) [])]
  have m := (routeEnt X).vertexValue s n hn x hx _ vt₀
  rw [(𝕋).sumOver_old_dim _ ((routeEnt X).zOld s n), alphabet_coupon_decoder ((routeEnt X).decMem s n)] at m
  have m' := congrArg (routeLetters X).K.complexEmbedding m
  simp only [map_mul, map_pow] at m'
  exact m'

/-- The period of the class wires of the entrance is the period of the datum. -/
theorem routeEntKit_N : (routeEntKit X).N = period := (routeEnt_spec X).1

theorem routeEntKit_str (s : Bool) (j : ℕ) : (routeEntKit X).str s j = [(strBlock s j, false)] := rfl

/-- **The boxes `B_f` hold the weights** (Lemma 14.21, (E3)): for the marks of a vertex at a legal half-degree `m`, the
product of the marked weights is a nonzero multiple of the field of the box of a vertex state of the grade of `m`. -/
theorem routeVCoupon_weight {s : Bool} {marks : List ℕ} {m : ℕ} (h : framedLegal D s marks m) :
    ∃ n, n < (routeEnt X).fieldCount s ∧ (routeVCoupon X s n).grade = gradeOf (routeEnt X).N m ∧
      ∃ lam : ℂ, lam ≠ 0 ∧ ∀ a, a < q →
        D.presentation.field.complexEmbedding
            ((marks.map fun k => ((framedFieldsOf D s).getD k fun _ => 0) a).prod) =
          lam * (routeVCoupon X s n).field a := by
  obtain ⟨n, hn, hg, lam, hlam, e⟩ := (routeEnt_spec X).2.2.2.2.1 s marks m h
  refine ⟨n, hn, hg, D.presentation.field.complexEmbedding lam,
    (map_ne_zero _).2 hlam, fun a ha => ?_⟩
  rw [e a ha, map_mul]
  show _ = _ * (routeLetters X).K.complexEmbedding ((routeLetters X).ι _)
  rw [(routeLetters X).ι_emb]

end Route

end SymPlGH.Paper.Section14RecordKit
