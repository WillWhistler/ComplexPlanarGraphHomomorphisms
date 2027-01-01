module

public import SymPlGH.Evaluation.Odd.Record.Structural

/-!
# Graded routings of basis tuples

Lemma 15.24 (the placements of the spanning family).

Positions are natural numbers: `idxAt s l` is the basis index of a basis tuple `s` of a word at the
position `l`, `degAt s l` its parity. For a map `f` of positions, `gradedRoute W U f` is the operator
`S_W → S_U` sending the basis tuple `x` to the tuple `y` with `y_p = x_{f p}`, with the Koszul sign
`(-1)^{∑ |y_p| |y_{p'}|}` over the pairs `p < p'` whose order `f` reverses (`routeExp`).

Main results:
* `gradedRoute_mul`: graded routings compose (the Koszul cocycle `route_cocycle`);
* `ConjBy φ f`: the map `φ` acts on states by conjugation of operator coordinates with
  `gradedRoute W U f`, on a source word of live pieces; `conjBy_swap` (the exchange of two letters in front),
  `ConjBy.idTensor` (a letter in front, through the evenness of `ω`), `ConjBy.comp`;
* `moveLeft_spec`, `routeMor_spec`: `moveLeft` and the routing maps of placements are structural and act
  by the graded routing of their positions; they are structural on the pieces of their words
  (`isStructuralIn_moveLeft`, `isStructuralIn_routeMor`);
* `permOp_eq_gradedRoute`: the positional place permutations of `WordPerm` are graded routings.

`ConjBy` and the statements on `moveLeft` and the routing maps hold at every member of the phase calculation over an
abstract action (`PhaseComp.ConjBy`, `PhaseComp.moveLeft_spec`, `PhaseComp.routeMor_spec`, …); at the verification
data they are the statements at the verification data as one member.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open RecordDatum
open scoped BigOperators

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The basis index of a basis tuple at a position (`0` beyond the word). -/
def idxAt : ∀ {U : List (Fin V.pieces)}, WordIdx V.spin U → ℕ → ℕ
  | [], _, _ => 0
  | _ :: _, s, 0 => s.1.val
  | _ :: _, s, l + 1 => idxAt s.2 l

/-- The parity of a basis tuple at a position (`0` beyond the word). -/
def degAt : ∀ {U : List (Fin V.pieces)}, WordIdx V.spin U → ℕ → ZMod 2
  | [], _, _ => 0
  | a :: _, s, 0 => V.parity a s.1.val
  | _ :: _, s, l + 1 => degAt s.2 l

/-- The Koszul exponent of a routing `f` at the target tuple `y`: the sum of `|y_p| |y_{p'}|` over the
pairs of positions `p < p'` with `f p' < f p`. -/
def routeExp (U : List (Fin V.pieces)) (f : ℕ → ℕ) (y : WordIdx V.spin U) : ZMod 2 :=
  ∑ p ∈ Finset.range U.length, ∑ p' ∈ Finset.range U.length,
    if p < p' ∧ f p' < f p then degAt y p * degAt y p' else 0

/-- **The graded routing** `S_W → S_U` of a map of positions `f`: `x ↦ (-1)^{routeExp} y` with
`y_p = x_{f p}`. -/
def gradedRoute (W U : List (Fin V.pieces)) (f : ℕ → ℕ) :
    Matrix (WordIdx V.spin U) (WordIdx V.spin W) ℂ :=
  Matrix.of fun y x =>
    if ∀ p < U.length, idxAt y p = idxAt x (f p) then sgn ℂ (routeExp U f y) else 0

/-- The entries of the graded route are the signs of the routing exponent on indices matching along
the route. -/
theorem gradedRoute_apply (W U : List (Fin V.pieces)) (f : ℕ → ℕ) (y : WordIdx V.spin U)
    (x : WordIdx V.spin W) :
    gradedRoute W U f y x =
      if ∀ p < U.length, idxAt y p = idxAt x (f p) then sgn ℂ (routeExp U f y) else 0 := rfl

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## Positions of basis tuples -/

/-- A conditional with a true condition is its first branch. -/
theorem iteTrue {α : Type} {c : Prop} [Decidable c] (a b : α) (h : c) : (if c then a else b) = a := by
  simp [h]

/-- A conditional with a false condition is its second branch. -/
theorem iteFalse {α : Type} {c : Prop} [Decidable c] (a b : α) (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The index at a position is below the spin of the piece there. -/
theorem idxAt_lt : ∀ {U : List (Fin V.pieces)} (x : WordIdx V.spin U) (l : ℕ) (hl : l < U.length),
    idxAt x l < V.spin U[l]
  | _ :: _, x, 0, _ => x.1.isLt
  | _ :: U, x, l + 1, hl => idxAt_lt (U := U) x.2 l (by simp at hl; omega)

/-- The degree at a position is the parity of the index there. -/
theorem degAt_eq : ∀ {U : List (Fin V.pieces)} (x : WordIdx V.spin U) (l : ℕ) (hl : l < U.length),
    degAt x l = V.parity U[l] (idxAt x l)
  | _ :: _, _, 0, _ => rfl
  | _ :: U, x, l + 1, hl => degAt_eq (U := U) x.2 l (by simp at hl; omega)

/-- Indices agreeing at every position are equal. -/
theorem idx_ext : ∀ {U : List (Fin V.pieces)} {x x' : WordIdx V.spin U},
    (∀ l < U.length, idxAt x l = idxAt x' l) → x = x'
  | [], _, _, _ => rfl
  | _ :: _, x, x', h =>
    Prod.ext (Fin.ext (h 0 (by simp))) (idx_ext fun l hl => h (l + 1) (by simp; omega))

/-- The basis tuple with prescribed indices at the positions. -/
def ofIdx : ∀ (U : List (Fin V.pieces)) (h : ℕ → ℕ), (∀ p (hp : p < U.length), h p < V.spin U[p]) →
    WordIdx V.spin U
  | [], _, _ => ()
  | _ :: U, h, hb => (⟨h 0, hb 0 (by simp)⟩,
      ofIdx U (fun p => h (p + 1)) fun p hp => hb (p + 1) (by simp; omega))

/-- The index built from `h` reads `h` at every position. -/
theorem idxAt_ofIdx : ∀ (U : List (Fin V.pieces)) (h : ℕ → ℕ)
    (hb : ∀ p (hp : p < U.length), h p < V.spin U[p]) (p : ℕ), p < U.length →
    idxAt (ofIdx U h hb) p = h p
  | [], _, _, _, hp => absurd hp (by simp)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: U, h, _, p + 1, hp => idxAt_ofIdx U (fun p => h (p + 1)) _ p (by simp at hp; omega)

/-! ## Valid routings and their composition -/

/-- **A routing of `W` onto `U`**: a map of positions, injective on the positions of `U`, into the
positions of `W`, carrying each letter of `U` to an equal letter of `W`, with words of equal length. -/
structure RouteValid (W U : List (Fin V.pieces)) (f : ℕ → ℕ) : Prop where
  len : W.length = U.length
  lt : ∀ p < U.length, f p < W.length
  inj : ∀ p < U.length, ∀ p' < U.length, f p = f p' → p = p'
  letter : ∀ p < U.length, W[f p]? = U[p]?

/-- A valid route sends each position to a position holding the same piece. -/
theorem RouteValid.get {W U : List (Fin V.pieces)} {f : ℕ → ℕ} (hf : RouteValid W U f) (p : ℕ)
    (hp : p < U.length) : W[f p]'(hf.lt p hp) = U[p] := by
  have h := hf.letter p hp
  rw [List.getElem?_eq_getElem (hf.lt p hp), List.getElem?_eq_getElem hp] at h
  exact Option.some.inj h

/-- Valid routes compose. -/
theorem RouteValid.comp {A B C : List (Fin V.pieces)} {f g : ℕ → ℕ} (hf : RouteValid A B f)
    (hg : RouteValid B C g) : RouteValid A C (fun p => f (g p)) where
  len := hf.len.trans hg.len
  lt p hp := hf.lt _ (hg.lt p hp)
  inj p hp p' hp' h := hg.inj p hp p' hp' (hf.inj _ (hg.lt p hp) _ (hg.lt p' hp') h)
  letter p hp := (hf.letter _ (hg.lt p hp)).trans (hg.letter p hp)

/-- Validity is preserved by changing the route off the positions. -/
theorem RouteValid.congr {W U : List (Fin V.pieces)} {f f' : ℕ → ℕ} (hf : RouteValid W U f)
    (h : ∀ p < U.length, f p = f' p) : RouteValid W U f' where
  len := hf.len
  lt p hp := h p hp ▸ hf.lt p hp
  inj p hp p' hp' e := hf.inj p hp p' hp' (by rw [h p hp, h p' hp']; exact e)
  letter p hp := h p hp ▸ hf.letter p hp

/-- The route exponent depends only on the route at the positions. -/
theorem routeExp_congr (U : List (Fin V.pieces)) {f f' : ℕ → ℕ} (h : ∀ p < U.length, f p = f' p)
    (y : WordIdx V.spin U) : routeExp U f y = routeExp U f' y := by
  unfold routeExp
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' => ?_
  rw [Finset.mem_range] at hp hp'
  rw [h p hp, h p' hp']

/-- The graded route depends only on the route at the positions. -/
theorem gradedRoute_congr (W U : List (Fin V.pieces)) {f f' : ℕ → ℕ}
    (h : ∀ p < U.length, f p = f' p) : gradedRoute W U f = gradedRoute W U f' := by
  ext y x
  have hc : (∀ p < U.length, idxAt y p = idxAt x (f p)) ↔
      (∀ p < U.length, idxAt y p = idxAt x (f' p)) :=
    forall₂_congr fun p hp => by rw [h p hp]
  simp only [gradedRoute_apply, hc, routeExp_congr U h y]

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- `sum_pairs_eq_zero` over the positions below `n`. -/
theorem sum_range_pairs_eq_zero (n : ℕ) (h k : ℕ → ℕ → ZMod 2) (hsymm : ∀ a b, k a b = k b a)
    (hdiag : ∀ a, h a a = 0) (hanti : ∀ a < n, ∀ b < n, a ≠ b → h a b + h b a = 0) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, h a b * k a b = 0 := by
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range]
  exact sum_pairs_eq_zero (fun a b : Fin n => h a b) (fun a b => k a b) (fun a b => hsymm a b)
    (fun a => hdiag a) (fun a b hab => hanti a a.isLt b b.isLt fun e => hab (Fin.ext e))

/-- **The Koszul cocycle of routings.** -/
theorem route_cocycle (n m : ℕ) (hnm : m = n) (f g : ℕ → ℕ) (dz dy : ℕ → ZMod 2)
    (hg_lt : ∀ p < n, g p < n) (hg_inj : ∀ p < n, ∀ p' < n, g p = g p' → p = p')
    (hf_inj : ∀ q < n, ∀ q' < n, f q = f q' → q = q') (hd : ∀ p < n, dy (g p) = dz p) :
    (∑ p ∈ Finset.range n, ∑ p' ∈ Finset.range n,
        if p < p' ∧ g p' < g p then dz p * dz p' else 0) +
      (∑ q ∈ Finset.range m, ∑ q' ∈ Finset.range m,
        if q < q' ∧ f q' < f q then dy q * dy q' else 0) =
      ∑ p ∈ Finset.range n, ∑ p' ∈ Finset.range n,
        if p < p' ∧ f (g p') < f (g p) then dz p * dz p' else 0 := by
  subst hnm
  let e : Fin m ≃ Fin m := Equiv.ofBijective (fun p => ⟨g p, hg_lt p p.isLt⟩)
    (Finite.injective_iff_bijective.mp fun p p' h =>
      Fin.ext (hg_inj p p.isLt p' p'.isLt (congrArg Fin.val h)))
  have reindex : (∑ q ∈ Finset.range m, ∑ q' ∈ Finset.range m,
      if q < q' ∧ f q' < f q then dy q * dy q' else 0) =
      ∑ p ∈ Finset.range m, ∑ p' ∈ Finset.range m,
        if g p < g p' ∧ f (g p') < f (g p) then dz p * dz p' else 0 := by
    rw [Finset.sum_range, Finset.sum_range]
    simp_rw [Finset.sum_range]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p' _ => ?_
    simp only [e, Equiv.ofBijective_apply, hd p p.isLt, hd p' p'.isLt]
  rw [reindex]
  have key := sum_range_pairs_eq_zero m
    (fun a b => (if a < b ∧ g b < g a then 1 else 0) +
      (if g a < g b ∧ f (g b) < f (g a) then 1 else 0) +
      (if a < b ∧ f (g b) < f (g a) then 1 else 0)) (fun a b => dz a * dz b)
    (fun a b => by ring) (fun a => by simp)
    (fun a ha b hb hab => by
      have hs : g a ≠ g b := fun h => hab (hg_inj a ha b hb h)
      have ht : f (g a) ≠ f (g b) := fun h => hs (hf_inj _ (hg_lt a ha) _ (hg_lt b hb) h)
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hs with h₂ | h₂ <;>
        rcases lt_or_gt_of_ne ht with h₃ | h₃ <;>
        simp [h₁, h₂, h₃, not_lt.mpr h₁.le, not_lt.mpr h₂.le, not_lt.mpr h₃.le, h2])
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul] at key
  rw [eq_neg_of_add_eq_zero_left key, ZMod.neg_eq_self_mod_two]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (iteFalse iteTrue route_cocycle)

/-- **Graded routings compose.** -/
theorem gradedRoute_mul {A B C : List (Fin V.pieces)} {f g : ℕ → ℕ} (hf : RouteValid A B f)
    (hg : RouteValid B C g) :
    gradedRoute B C g * gradedRoute A B f = gradedRoute A C (fun p => f (g p)) := by
  ext z x
  have hb : ∀ q (hq : q < B.length), idxAt x (f q) < V.spin B[q] := fun q hq => by
    have h1 := idxAt_lt x (f q) (hf.lt q hq)
    rwa [hf.get q hq] at h1
  set y₀ := ofIdx B (fun q => idxAt x (f q)) hb with hy₀def
  have hy₀ : ∀ q < B.length, idxAt y₀ q = idxAt x (f q) := fun q hq => idxAt_ofIdx _ _ _ q hq
  rw [Matrix.mul_apply, Finset.sum_eq_single y₀]
  · simp only [gradedRoute_apply]
    rw [iteTrue _ _ hy₀]
    by_cases H : ∀ p < C.length, idxAt z p = idxAt x (f (g p))
    · have H' : ∀ p < C.length, idxAt z p = idxAt y₀ (g p) := fun p hp => by
        rw [hy₀ _ (hg.lt p hp)]; exact H p hp
      rw [iteTrue _ _ H', iteTrue _ _ H, ← sgn_add]
      congr 1
      exact route_cocycle C.length B.length hg.len f g (degAt z) (degAt y₀)
        (fun p hp => hg.len ▸ hg.lt p hp) hg.inj
        (fun q hq q' hq' => hf.inj q (hg.len ▸ hq) q' (hg.len ▸ hq'))
        (fun p hp => by
          rw [degAt_eq y₀ (g p) (hg.lt p hp), degAt_eq z p hp, hy₀ _ (hg.lt p hp), H p hp]
          congr 1
          exact hg.get p hp)
    · have H' : ¬ ∀ p < C.length, idxAt z p = idxAt y₀ (g p) := fun h' =>
        H fun p hp => (h' p hp).trans (hy₀ _ (hg.lt p hp))
      rw [iteFalse _ _ H', iteFalse _ _ H, zero_mul]
  · intro y _ hy
    have hne : ¬ ∀ q < B.length, idxAt y q = idxAt x (f q) := fun h =>
      hy (idx_ext fun q hq => (h q hq).trans (hy₀ q hq).symm)
    rw [gradedRoute_apply A B f y x, iteFalse _ _ hne, mul_zero]
  · simp

/-- The graded route along the identity is the identity. -/
theorem gradedRoute_id (U : List (Fin V.pieces)) {f : ℕ → ℕ} (hf : ∀ p < U.length, f p = p) :
    gradedRoute U U f = 1 := by
  ext y x
  rw [gradedRoute_apply, Matrix.one_apply]
  have he : routeExp U f y = 0 := by
    unfold routeExp
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun p' hp' => ?_
    rw [Finset.mem_range] at hp hp'
    rw [hf p hp, hf p' hp']
    simp only [ite_eq_right_iff, and_imp]
    intro h1 h2
    omega
  by_cases hxy : y = x
  · subst hxy
    rw [iteTrue _ _ (fun p hp => by rw [hf p hp]), he]
    simp [sgn]
  · rw [iteFalse _ _ (fun h => hxy (idx_ext fun p hp => by rw [h p hp, hf p hp])),
      iteFalse _ _ hxy]

/-! ## Maps acting by graded routings -/

/-- The identity route is valid. -/
theorem routeValid_id (U : List (Fin V.pieces)) {f : ℕ → ℕ} (hf : ∀ p < U.length, f p = p) :
    RouteValid U U f where
  len := rfl
  lt p hp := by rw [hf p hp]; exact hp
  inj p hp p' hp' h := by rw [hf p hp, hf p' hp'] at h; exact h
  letter p hp := by rw [hf p hp]

/-- Validity is preserved by casting the source. -/
theorem RouteValid.castSrc {W W' U : List (Fin V.pieces)} (h : W = W') {f : ℕ → ℕ}
    (hc : RouteValid W' U f) : RouteValid W U f := by
  subst h
  exact hc

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The elementary routings -/

/-- The exchange of the first two positions. -/
def swapFun : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | p + 2 => p + 2

/-- A routing with one fixed position put in front. -/
def shiftFun (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => f p + 1

/-- The routing of `moveLeft`: the position `q` carried to the front. -/
def mvFun (q : ℕ) : ℕ → ℕ
  | 0 => q
  | p + 1 => if p < q then p else p + 1

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (shiftFun swapFun)

/-- The swap of the first two positions is a valid route. -/
theorem routeValid_swap (b a : Fin V.pieces) (rest : List (Fin V.pieces)) :
    RouteValid (b :: a :: rest) (a :: b :: rest) swapFun where
  len := rfl
  lt p hp := by
    rcases p with _ | _ | p <;> simp [swapFun] at hp ⊢
    omega
  inj p hp p' hp' h := by
    rcases p with _ | _ | p <;> rcases p' with _ | _ | p' <;> simp [swapFun] at h ⊢
    omega
  letter p hp := by
    rcases p with _ | _ | p <;> simp [swapFun]

/-- Shifting a valid route past a head piece is valid. -/
theorem RouteValid.shift (u : Fin V.pieces) {W U : List (Fin V.pieces)} {f : ℕ → ℕ}
    (hf : RouteValid W U f) : RouteValid (u :: W) (u :: U) (shiftFun f) where
  len := by simp [hf.len]
  lt p hp := by
    rcases p with _ | p
    · simp [shiftFun]
    · have := hf.lt p (by simp at hp; omega)
      simp [shiftFun]
      omega
  inj p hp p' hp' h := by
    rcases p with _ | p <;> rcases p' with _ | p' <;> simp [shiftFun] at h ⊢
    exact hf.inj p (by simp at hp; omega) p' (by simp at hp'; omega) h
  letter p hp := by
    rcases p with _ | p
    · simp [shiftFun]
    · simpa [shiftFun] using hf.letter p (by simp at hp; omega)

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- Conjugation by a signed permutation matrix. -/
theorem conj_apply_of_perm {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Matrix I J ℂ) (e : I → J) (s : I → ℂ) (hG : ∀ y x, G y x = if x = e y then s y else 0)
    (hs : ∀ y, star (s y) = s y) (X : Matrix J J ℂ) (y y' : I) :
    (G * X * Gᴴ) y y' = s y * X (e y) (e y') * s y' := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hG, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star, star_zero, hs, mul_ite, mul_zero]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (iteFalse swapFun)

/-- The entries of the graded route of a swap are the signs of the product of the two parities. -/
theorem gradedRoute_swap_apply (b a : Fin V.pieces) (rest : List (Fin V.pieces))
    (r₁ : Fin (V.spin a)) (r₂ : Fin (V.spin b)) (rr : WordIdx V.spin rest)
    (x : WordIdx V.spin (b :: a :: rest)) :
    gradedRoute (b :: a :: rest) (a :: b :: rest) swapFun (r₁, (r₂, rr)) x =
      if x = (r₂, (r₁, rr)) then sgn ℂ (V.parity a r₁.val * V.parity b r₂.val) else 0 := by
  rw [gradedRoute_apply]
  have hcond : (∀ p < (a :: b :: rest).length,
      idxAt (V := V) (U := a :: b :: rest) (r₁, (r₂, rr)) p = idxAt x (swapFun p)) ↔
      x = (r₂, (r₁, rr)) := by
    constructor
    · intro h
      apply idx_ext
      intro l hl
      rcases l with _ | _ | l
      · exact (h 1 (by simp)).symm
      · exact (h 0 (by simp)).symm
      · exact (h (l + 2) (by simp at hl ⊢; omega)).symm
    · rintro rfl p _
      rcases p with _ | _ | p <;> rfl
  have hexp : routeExp (a :: b :: rest) swapFun (r₁, (r₂, rr)) =
      V.parity a r₁.val * V.parity b r₂.val := by
    unfold routeExp
    have hF : ∀ p p', (if p < p' ∧ swapFun p' < swapFun p then
        degAt (V := V) (U := a :: b :: rest) (r₁, (r₂, rr)) p *
          degAt (V := V) (U := a :: b :: rest) (r₁, (r₂, rr)) p' else 0) =
        if p = 0 ∧ p' = 1 then V.parity a r₁.val * V.parity b r₂.val else 0 := by
      intro p p'
      by_cases h : p = 0 ∧ p' = 1
      · obtain ⟨rfl, rfl⟩ := h
        simp [swapFun, degAt]
      · rw [iteFalse _ _ h, iteFalse]
        rintro ⟨hlt, hsw⟩
        apply h
        rcases p with _ | _ | p <;> rcases p' with _ | _ | p' <;> simp only [swapFun] at hlt hsw ⊢ <;>
          omega
    simp only [hF, ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.mem_range]
    simp
  simp only [hcond, hexp]

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The sign identity of the exchange of two sites in front of a word. -/
theorem swap_sign (r₁ c₁ r₂ c₂ w t : ZMod 2) :
    (r₂ + c₂) * (r₁ + c₁) + (c₂ * ((r₁ + c₁) + w) + (c₁ * w + t)) =
      (c₁ * ((r₂ + c₂) + w) + (c₂ * w + t)) + r₁ * r₂ + c₁ * c₂ := by
  revert r₁ c₁ r₂ c₂ w t
  decide

/-- A sign identity: `A + B = C + D + E` gives the corresponding equality of signed products. -/
theorem sgn_identity (A B C D E : ZMod 2) (x : ℂ) (h : A + B = C + D + E) :
    sgn ℂ A * (sgn ℂ B * x) = sgn ℂ C * (sgn ℂ D * x * sgn ℂ E) := by
  have hself : ∀ t : ZMod 2, t + t = 0 := by decide
  have hB : B = A + (C + D + E) := by
    linear_combination h - hself A
  have hsq : sgn ℂ A * sgn ℂ A = 1 := by
    rw [← sgn_add, hself, sgn]; simp
  rw [hB, sgn_add, sgn_add, sgn_add]
  linear_combination (sgn ℂ C * sgn ℂ D * sgn ℂ E * x) * hsq

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (shiftFun)

/-- The block of an operator on `u W` at a pair of indices of the first letter. -/
def blockOp {u : Fin V.pieces} {W : List (Fin V.pieces)}
    (X : Matrix (WordIdx V.spin ([u] ++ W)) (WordIdx V.spin ([u] ++ W)) ℂ) (i j : Fin (V.spin u)) :
    Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ :=
  Matrix.of fun r c => X (i, r) (j, c)

/-- The coordinates of an operator on `u :: W` are the signed coordinates of its block operators. -/
theorem opCoords_cons (u : Fin V.pieces) (W : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin ([u] ++ W)) (WordIdx V.spin ([u] ++ W)) ℂ)
    (c₁ : Overlap.SiteIdx (pieceSites V.spin V.parity) u)
    (cr : Overlap.WordSiteIdx (pieceSites V.spin V.parity) W)
    (u₀ : Overlap.WordSiteIdx (pieceSites V.spin V.parity) []) :
    opCoords ([u] ++ W) X ((c₁, cr) : Overlap.WordSiteIdx (pieceSites V.spin V.parity) ([u] ++ W)) u₀ =
      sgn ℂ (V.parity u c₁.2.val * Overlap.wordParity (pieceSites V.spin V.parity) cr) *
        opCoords W (blockOp X c₁.1 c₁.2) cr () := by
  change sgn ℂ (V.parity u c₁.2.val * Overlap.wordParity (pieceSites V.spin V.parity) cr +
      spinorDensity.signExp cr) * X (c₁.1, spinorDensity.rowOf cr) (c₁.2, spinorDensity.colOf cr) = _
  simp only [opCoords, Matrix.of_apply, blockOp, sgn_add]
  ring

/-- The graded route of a shifted route acts on the head as the identity and on the tail as the
graded route. -/
theorem gradedRoute_shift_apply (u : Fin V.pieces) (W U : List (Fin V.pieces)) (f : ℕ → ℕ)
    (a : Fin (V.spin u)) (r : WordIdx V.spin U) (a' : Fin (V.spin u)) (x : WordIdx V.spin W) :
    gradedRoute (u :: W) (u :: U) (shiftFun f) (a, r) (a', x) =
      if a' = a then gradedRoute W U f r x else 0 := by
  rw [gradedRoute_apply, gradedRoute_apply]
  have hcond : (∀ p < (u :: U).length,
      idxAt (V := V) (U := u :: U) (a, r) p = idxAt (V := V) (U := u :: W) (a', x) (shiftFun f p)) ↔
      (a' = a ∧ ∀ p < U.length, idxAt r p = idxAt x (f p)) := by
    constructor
    · intro h
      exact ⟨Fin.ext (h 0 (by simp)).symm, fun p hp => h (p + 1) (by simp; omega)⟩
    · rintro ⟨rfl, h⟩ p hp
      rcases p with _ | p
      · rfl
      · exact h p (by simp at hp; omega)
  have hexp : routeExp (u :: U) (shiftFun f) (a, r) = routeExp U f r := by
    unfold routeExp
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [Finset.sum_range_succ', shiftFun, Nat.not_lt_zero, false_and, ite_false,
      add_zero, Finset.sum_const_zero, Nat.add_lt_add_iff_right, degAt, and_false]
  simp only [hcond, hexp]
  by_cases ha : a' = a <;> simp [ha]

/-- Conjugating by a shifted graded route acts blockwise as conjugating the block operators. -/
theorem conj_shift_apply (u : Fin V.pieces) (W U : List (Fin V.pieces)) (f : ℕ → ℕ)
    (X : Matrix (WordIdx V.spin (u :: W)) (WordIdx V.spin (u :: W)) ℂ) (a b : Fin (V.spin u))
    (r c : WordIdx V.spin U) :
    (gradedRoute (u :: W) (u :: U) (shiftFun f) * X * (gradedRoute (u :: W) (u :: U) (shiftFun f))ᴴ)
        (a, r) (b, c) =
      (gradedRoute W U f * blockOp X a b * (gradedRoute W U f)ᴴ) r c := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type]
  simp only [gradedRoute_shift_apply, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star, star_zero,
    mul_ite, mul_zero, blockOp, Matrix.of_apply]

/-! ## Moving a letter left and the routing maps -/

/-! ## The positional place permutations as graded routings -/

/-- The word function of an index reads the index at each position. -/
theorem wordFun_val : ∀ (U : List (Fin V.pieces)) (y : WordIdx V.spin U) (i : Fin U.length),
    ((V.wordFun U y) i).val = idxAt y i.val
  | [], _, i => i.elim0
  | a :: U, y, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact wordFun_val U y.2 j

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- Casting an element of `Fin m` keeps its value. -/
theorem fin_cast_val {m n : ℕ} (h : Fin m = Fin n) (v : Fin m) : (cast h v).val = v.val := by
  have hmn : m = n := by simpa using Fintype.card_congr (Equiv.cast h)
  subst hmn
  rfl

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (fin_cast_val iteFalse iteTrue)

/-- **The positional place permutation is the graded routing of its inverse**: `V.permOp U σ` sends
the basis tuple `x` to `y` with `y_p = x_{σ⁻¹ p}`, with the sign of `permMat`. -/
theorem permOp_eq_gradedRoute (U : List (Fin V.pieces)) (σ : Equiv.Perm (Fin U.length))
    (hσ : ∀ i, U.get (σ⁻¹ i) = U.get i) :
    V.permOp U σ = gradedRoute U U (fun p => if h : p < U.length then (σ⁻¹ ⟨p, h⟩).val else p) := by
  set f : ℕ → ℕ := fun p => if h : p < U.length then (σ⁻¹ ⟨p, h⟩).val else p with hfdef
  have hf : ∀ i : Fin U.length, f i.val = (σ⁻¹ i).val := fun i => by simp [hfdef, i.isLt]
  simp only [permOp, hσ, implies_true, ↓reduceDIte]
  ext y x
  rw [Matrix.submatrix_apply, permMat_apply, gradedRoute_apply]
  have hcond : (V.wordFun U y = permIdx V.spinFamily U.get U.get σ (fun i => (hσ i).symm) (V.wordFun U x)) ↔
      ∀ p < U.length, idxAt y p = idxAt x (f p) := by
    constructor
    · intro h p hp
      have h1 := congrArg (fun g => (g ⟨p, hp⟩).val) h
      simp only [permIdx, wordFun_val, fin_cast_val] at h1
      rw [hf ⟨p, hp⟩]
      exact h1
    · intro h
      funext i
      apply Fin.ext
      simp only [permIdx, wordFun_val, fin_cast_val]
      rw [← hf i]
      exact h i.val i.isLt
  by_cases H : ∀ p < U.length, idxAt y p = idxAt x (f p)
  · rw [iteTrue _ _ (hcond.mpr H), iteTrue _ _ H]
    congr 1
    have hD : ∀ a : Fin U.length, degAt y (σ a).val = V.spinDeg _ (V.wordFun U x a) := by
      intro a
      rw [degAt_eq y _ (σ a).isLt, H _ (σ a).isLt, hf (σ a), show σ⁻¹ (σ a) = a by simp]
      simp only [spinDeg, wordFun_val]
      congr 1
      have := hσ (σ a)
      rw [show σ⁻¹ (σ a) = a by simp] at this
      exact this.symm
    have hinv : ∀ a : Fin U.length, σ⁻¹ (σ a) = a := fun a => by simp
    unfold routeExp koszulExp
    rw [Finset.sum_range]
    simp_rw [Finset.sum_range]
    symm
    rw [← Equiv.sum_comp σ]
    refine (Finset.sum_congr rfl fun a _ => (Equiv.sum_comp σ _).symm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hf, hinv, hD]
    by_cases h1 : a < b <;> by_cases h2 : σ b < σ a
    · rw [iteTrue _ _ ⟨Fin.lt_def.mp h2, Fin.lt_def.mp h1⟩, iteTrue _ _ ⟨h1, h2⟩, mul_comm]
    · rw [iteFalse _ _ (fun h => h2 (Fin.lt_def.mpr h.1)), iteFalse _ _ (fun h => h2 h.2)]
    · rw [iteFalse _ _ (fun h => h1 (Fin.lt_def.mpr h.2)), iteFalse _ _ (fun h => h1 h.1)]
    · rw [iteFalse _ _ (fun h => h2 (Fin.lt_def.mpr h.1)), iteFalse _ _ (fun h => h2 h.2)]
  · rw [iteFalse _ _ (fun h => H (hcond.mp h)), iteFalse _ _ H]

end VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (swapFun shiftFun mvFun conj_apply_of_perm swap_sign sgn_identity iteFalse iteTrue
  siteKron_two_apply siteKron_cons_apply)
open VerShared (RouteValid routeValid_id gradedRoute gradedRoute_mul gradedRoute_congr gradedRoute_id routeValid_swap
  gradedRoute_swap_apply blockOp opCoords_cons conj_shift_apply word_split opCoords)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## Maps acting by graded routings at a member -/

/-- **`φ` acts on states by the graded routing `f`**: conjugation of operator coordinates, on a source word of
live pieces (on a word with a dead piece every actual map vanishes). -/
def ConjBy {W U : List (Fin V.pieces)} (φ : C.NMor W U) (f : ℕ → ℕ) : Prop :=
  C.LiveWord W → ∀ X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ,
    φ.ω * opCoords W X = opCoords U (gradedRoute W U f * X * (gradedRoute W U f)ᴴ)

/-- A routing carries a word of live pieces to a word of live pieces. -/
theorem routeValid_liveWord {W U : List (Fin V.pieces)} {f : ℕ → ℕ} (hf : RouteValid W U f)
    (hW : C.LiveWord W) : C.LiveWord U := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [← hf.get i hi]
  exact hW _ (List.getElem_mem _)

/-- A routing comes from a word of live pieces when it goes to one: it is a bijection of the positions. -/
theorem routeValid_liveWord_src {W U : List (Fin V.pieces)} {f : ℕ → ℕ} (hf : RouteValid W U f)
    (hU : C.LiveWord U) : C.LiveWord W := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  let g : Fin U.length → Fin W.length := fun i => ⟨f i, hf.lt i i.2⟩
  have hg : Function.Injective g := fun a b h => Fin.ext (hf.inj a a.2 b b.2 (congrArg Fin.val h))
  have hcard : Fintype.card (Fin U.length) = Fintype.card (Fin W.length) := by simp [hf.len]
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hcard⟩).2 ⟨j, hj⟩
  have hfi : f i = j := congrArg Fin.val hi
  subst hfi
  rw [hf.get i i.2]
  exact hU _ (List.getElem_mem _)

/-- Conjugation along routes composes. -/
theorem ConjBy.comp {W U X' : List (Fin V.pieces)} {φ : C.NMor W U} {ψ : C.NMor U X'} {f g : ℕ → ℕ}
    (hf : RouteValid W U f) (hg : RouteValid U X' g) (h₁ : ConjBy φ f) (h₂ : ConjBy ψ g) :
    ConjBy (ψ.comp φ) (fun p => f (g p)) := by
  intro hW X
  rw [NMor.ω_comp, Matrix.mul_assoc, h₁ hW, h₂ (routeValid_liveWord hf hW), ← gradedRoute_mul hf hg,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Conjugation along a route is preserved by changing the route off the positions. -/
theorem ConjBy.congr {W U : List (Fin V.pieces)} {φ : C.NMor W U} {f f' : ℕ → ℕ} (hc : ConjBy φ f)
    (h : ∀ p < U.length, f p = f' p) : ConjBy φ f' := by
  intro hW X
  rw [hc hW X, gradedRoute_congr W U h]

/-- The identity conjugates along the identity route. -/
theorem conjBy_id (U : List (Fin V.pieces)) {f : ℕ → ℕ} (hf : ∀ p < U.length, f p = p) :
    ConjBy (NMor.id C U) f := by
  intro hU X
  rw [NMor.ω_id U hU, gradedRoute_id U hf, Matrix.one_mul, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one]

/-- Conjugation along a route is preserved by casting the source. -/
theorem ConjBy.castSrc {W W' U : List (Fin V.pieces)} (h : W = W') {φ : C.NMor W' U} {f : ℕ → ℕ}
    (hc : ConjBy φ f) : ConjBy (NMor.castSrc C h φ) f := by
  subst h
  exact hc

/-- **The exchange of the first two letters acts by the graded exchange.** -/
theorem conjBy_swap (b a : Fin V.pieces) (rest : List (Fin V.pieces)) :
    ConjBy ((NMor.symm C b a).tensor (NMor.id C rest)) swapFun := by
  intro hlive X
  have hb : C.Live b := hlive b (by simp)
  have ha : C.Live a := hlive a (by simp)
  have hr : C.LiveWord rest := fun p hp => hlive p (by simp [hp])
  have hG : ∀ y x, gradedRoute ([b, a] ++ rest) ([a, b] ++ rest) swapFun y x =
      if x = (y.2.1, (y.1, y.2.2)) then sgn ℂ (V.parity a y.1.val * V.parity b y.2.1.val) else 0 :=
    fun y x => gradedRoute_swap_apply b a rest y.1 y.2.1 y.2.2 x
  have hconj := conj_apply_of_perm (gradedRoute ([b, a] ++ rest) ([a, b] ++ rest) swapFun)
    (fun y => (y.2.1, (y.1, y.2.2))) (fun y => sgn ℂ (V.parity a y.1.val * V.parity b y.2.1.val)) hG
    (fun y => by simp only [sgn]; split_ifs <;> simp) X
  have key : ∀ (z₁ : Overlap.SiteIdx (pieceSites V.spin V.parity) a)
      (z₂ : Overlap.SiteIdx (pieceSites V.spin V.parity) b)
      (zr : Overlap.WordSiteIdx (pieceSites V.spin V.parity) rest)
      (u : Overlap.WordSiteIdx (pieceSites V.spin V.parity) []),
      (((NMor.symm C b a).tensor (NMor.id C rest)).ω * opCoords ([b, a] ++ rest) X)
          ((z₁, (z₂, zr)) : Overlap.WordSiteIdx (pieceSites V.spin V.parity) ([a, b] ++ rest)) u =
        opCoords ([a, b] ++ rest)
          (gradedRoute ([b, a] ++ rest) ([a, b] ++ rest) swapFun * X *
            (gradedRoute ([b, a] ++ rest) ([a, b] ++ rest) swapFun)ᴴ) (z₁, (z₂, zr)) u := by
    intro z₁ z₂ zr u
    have hoff : ∀ (c₁ : Overlap.SiteIdx (pieceSites V.spin V.parity) b)
        (c₂ : Overlap.SiteIdx (pieceSites V.spin V.parity) a)
        (cr : Overlap.WordSiteIdx (pieceSites V.spin V.parity) rest),
        ((c₁, (c₂, cr)) : Overlap.WordSiteIdx (pieceSites V.spin V.parity) ([b, a] ++ rest)) ≠
          (z₂, (z₁, zr)) →
        Overlap.siteKron (Overlap.siteSwap (S := pieceSites V.spin V.parity) (𝕜 := ℂ) b a)
            (1 : Overlap.SiteMatrix ℂ (pieceSites V.spin V.parity) rest rest)
            ((z₁, (z₂, zr)) : Overlap.WordSiteIdx (pieceSites V.spin V.parity) ([a, b] ++ rest))
            ((c₁, (c₂, cr)) : Overlap.WordSiteIdx (pieceSites V.spin V.parity) ([b, a] ++ rest)) = 0 := by
      intro c₁ c₂ cr hc
      rw [siteKron_two_apply]
      by_cases h : z₁ = c₂ ∧ z₂ = c₁
      · obtain ⟨rfl, rfl⟩ := h
        have hr : zr ≠ cr := fun e => hc (by rw [e])
        rw [Matrix.one_apply_ne hr, mul_zero]
      · have : Overlap.siteSwap (S := pieceSites V.spin V.parity) (𝕜 := ℂ) b a (z₁, (z₂, ()))
            (c₁, (c₂, ())) = 0 := by
          simp only [Overlap.siteSwap, Matrix.of_apply]
          rw [iteFalse]
          exact fun h' => h ⟨h'.1, h'.2⟩
        rw [this, zero_mul]
    rw [Matrix.mul_apply, NMor.ω_tensor, NMor.ω_symm b a hb ha, NMor.ω_id rest hr]
    refine (Finset.sum_eq_single
      ((z₂, (z₁, zr)) : Overlap.WordSiteIdx (pieceSites V.spin V.parity) ([b, a] ++ rest))
      (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · exact (congrArg (· * opCoords ([b, a] ++ rest) X c u) (hoff c.1 c.2.1 c.2.2 hc)).trans
        (zero_mul _)
    · rw [siteKron_two_apply]
      have hs : Overlap.siteSwap (S := pieceSites V.spin V.parity) (𝕜 := ℂ) b a (z₁, (z₂, ()))
          (z₂, (z₁, ())) = sgn ℂ (Overlap.siteParity (pieceSites V.spin V.parity) z₂ *
            Overlap.siteParity (pieceSites V.spin V.parity) z₁) := by
        simp [Overlap.siteSwap]
      rw [hs, Matrix.one_apply_eq, mul_one]
      simp only [opCoords, Matrix.of_apply]
      rw [hconj]
      simp only [spinorDensity.signExp, spinorDensity.rowOf, spinorDensity.colOf, Overlap.wordParity,
        Overlap.siteParity]
      exact sgn_identity _ _ _ _ _ _ (swap_sign _ _ _ _ _ _)
  ext z u
  exact key z.1 z.2.1 z.2.2 u

/-- The fibre of a neutral map is even: each entry is the parity-signed entry. -/
theorem NMor.ω_even_entry {W U : List (Fin V.pieces)} (φ : C.NMor W U) (e : ZMod 2)
    (z : Overlap.WordSiteIdx (pieceSites V.spin V.parity) U)
    (c : Overlap.WordSiteIdx (pieceSites V.spin V.parity) W) :
    φ.ω z c * sgn ℂ (e * Overlap.wordParity (pieceSites V.spin V.parity) c) =
      sgn ℂ (e * Overlap.wordParity (pieceSites V.spin V.parity) z) * φ.ω z c := by
  have h2 : φ.ω z c * sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) c) =
      sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) z) * φ.ω z c := by
    have h : (φ.ω * Overlap.parityOp (𝕜 := ℂ) (S := pieceSites V.spin V.parity) W) z c =
        (Overlap.parityOp (𝕜 := ℂ) (S := pieceSites V.spin V.parity) U * φ.ω) z c :=
      congrFun (congrFun (C.omega_even φ.1 φ.2) z) c
    rwa [Overlap.parityOp, Overlap.parityOp, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hcases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hcases e with rfl | rfl
  · rw [zero_mul, zero_mul]
    simp [sgn]
  · rw [one_mul, one_mul]
    exact h2

/-- **A routing tensored with the identity of a letter in front.** -/
theorem ConjBy.idTensor (u : Fin V.pieces) {W U : List (Fin V.pieces)} {φ : C.NMor W U} {f : ℕ → ℕ}
    (hc : ConjBy φ f) : ConjBy ((NMor.id C [u]).tensor φ) (shiftFun f) := by
  intro hlive X
  have hu : C.Live u := hlive u (by simp)
  have hW : C.LiveWord W := fun p hp => hlive p (by simp [hp])
  have key : ∀ (z₁ : Overlap.SiteIdx (pieceSites V.spin V.parity) u)
      (zr : Overlap.WordSiteIdx (pieceSites V.spin V.parity) U)
      (u₀ : Overlap.WordSiteIdx (pieceSites V.spin V.parity) []),
      (((NMor.id C [u]).tensor φ).ω * opCoords ([u] ++ W) X)
          ((z₁, zr) : Overlap.WordSiteIdx (pieceSites V.spin V.parity) ([u] ++ U)) u₀ =
        opCoords ([u] ++ U) (gradedRoute ([u] ++ W) ([u] ++ U) (shiftFun f) * X *
          (gradedRoute ([u] ++ W) ([u] ++ U) (shiftFun f))ᴴ) (z₁, zr) u₀ := by
    intro z₁ zr u₀
    have hL : (((NMor.id C [u]).tensor φ).ω * opCoords ([u] ++ W) X)
        ((z₁, zr) : Overlap.WordSiteIdx (pieceSites V.spin V.parity) ([u] ++ U)) u₀ =
        sgn ℂ (V.parity u z₁.2.val * Overlap.wordParity (pieceSites V.spin V.parity) zr) *
          (φ.ω * opCoords W (blockOp X z₁.1 z₁.2)) zr () := by
      rw [Matrix.mul_apply, NMor.ω_tensor, NMor.ω_id [u] (liveWord_single hu)]
      refine (Fintype.sum_prod_type _).trans ?_
      rw [Finset.sum_eq_single z₁]
      · rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun cr _ => ?_
        rw [siteKron_cons_apply, Matrix.one_apply_eq, one_mul, opCoords_cons, ← mul_assoc,
          NMor.ω_even_entry, mul_assoc]
      · intro c₁ _ hc₁
        refine Finset.sum_eq_zero fun cr _ => ?_
        rw [siteKron_cons_apply, Matrix.one_apply_ne (fun e => hc₁ (congrArg Prod.fst e).symm),
          zero_mul, zero_mul]
      · simp
    have hR : opCoords ([u] ++ U) (gradedRoute ([u] ++ W) ([u] ++ U) (shiftFun f) * X *
          (gradedRoute ([u] ++ W) ([u] ++ U) (shiftFun f))ᴴ)
          ((z₁, zr) : Overlap.WordSiteIdx (pieceSites V.spin V.parity) ([u] ++ U)) u₀ =
        sgn ℂ (V.parity u z₁.2.val * Overlap.wordParity (pieceSites V.spin V.parity) zr) *
          opCoords U (gradedRoute W U f * blockOp X z₁.1 z₁.2 * (gradedRoute W U f)ᴴ) zr () := by
      rw [opCoords_cons]
      congr 2
      ext r c
      exact conj_shift_apply u W U f X z₁.1 z₁.2 r c
    exact hL.trans ((congrArg _ (congrFun (congrFun (hc hW _) zr) ())).trans hR.symm)
  ext z u₀
  exact key z.1 z.2 u₀

/-- **`moveLeft` acts by the graded routing carrying the moved letter to the front.** -/
theorem moveLeft_spec (a : Fin V.pieces) :
    ∀ U W : List (Fin V.pieces),
      RouteValid (U ++ a :: W) (a :: (U ++ W)) (mvFun U.length) ∧
        ConjBy (NMor.moveLeft C a U W) (mvFun U.length) ∧ C.IsStructural (NMor.moveLeft C a U W)
  | [], W => by
    have hid : ∀ p < (a :: (([] : List (Fin V.pieces)) ++ W)).length,
        mvFun ([] : List (Fin V.pieces)).length p = p := by
      intro p _
      rcases p with _ | p <;> simp [mvFun]
    exact ⟨routeValid_id _ hid, conjBy_id _ hid, IsStructural.id _⟩
  | b :: U, W => by
    obtain ⟨hv, hc, hs⟩ := moveLeft_spec a U W
    have hv₁ := hv.shift b
    have hv₂ := routeValid_swap b a (U ++ W)
    have hfun : ∀ p < (a :: (b :: U ++ W)).length,
        shiftFun (mvFun U.length) (swapFun p) = mvFun (b :: U).length p := by
      intro p _
      rcases p with _ | _ | p
      · simp [swapFun, shiftFun, mvFun]
      · simp [swapFun, shiftFun, mvFun]
      · simp only [swapFun, shiftFun, mvFun, List.length_cons]
        split_ifs <;> omega
    refine ⟨(hv₁.comp hv₂).congr hfun, ?_, ?_⟩
    · exact (ConjBy.comp hv₁ hv₂ (hc.idTensor b) (conjBy_swap b a (U ++ W))).congr hfun
    · exact IsStructural.comp (IsStructural.tensor (IsStructural.symm _ _) (IsStructural.id _))
        (IsStructural.tensor (IsStructural.id _) hs)

/-- **`moveLeft` is structural on the pieces of its words.** -/
theorem isStructuralIn_moveLeft {P : Fin V.pieces → Prop} (a : Fin V.pieces) :
    ∀ U W : List (Fin V.pieces), (∀ p ∈ U ++ a :: W, P p) → C.IsStructuralIn P (NMor.moveLeft C a U W)
  | [], W, hP => IsStructuralIn.id _ fun p hp => hP p (by simpa using hp)
  | b :: U, W, hP => by
    have hb : P b := hP b (by simp)
    have ha : P a := hP a (by simp)
    exact IsStructuralIn.comp
      (IsStructuralIn.tensor (IsStructuralIn.symm _ _ hb ha) (IsStructuralIn.id _ fun p hp => hP p (by
        simp only [List.mem_append, List.mem_cons] at hp ⊢
        tauto)))
      (IsStructuralIn.tensor (IsStructuralIn.id _ fun p hp => hP p (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        simp [hp]))
        (isStructuralIn_moveLeft a U W fun p hp => hP p (by
          simp only [List.mem_append, List.mem_cons] at hp ⊢
          tauto)))

/-- **The routing map of a placement acts by the graded routing of its positions** (Section 15): for
a list `ord` of distinct positions, `routeMor C W U ord = some φ` makes `φ` structural,
`ord` a valid routing, and `φ` acts on states by conjugation with `gradedRoute W U ord`. -/
theorem routeMor_spec : ∀ (U W : List (Fin V.pieces)) (ord : List ℕ) (φ : C.NMor W U),
    ord.Nodup → routeMor C W U ord = some φ →
      ord.length = U.length ∧ RouteValid W U (fun p => ord.getD p 0) ∧
        ConjBy φ (fun p => ord.getD p 0) ∧ C.IsStructural φ
  | [], W, [], φ, _, h => by
    simp only [routeMor] at h
    split_ifs at h with hW
    · subst hW
      cases h
      refine ⟨rfl, routeValid_id _ (fun p hp => absurd hp (by simp)), ?_, ?_⟩
      · exact (conjBy_id [] (fun p hp => absurd hp (by simp))).castSrc rfl
      · exact (IsStructural.id _).castSrc rfl
  | [], _, _ :: _, _, _, h => by simp [routeMor] at h
  | _ :: _, _, [], _, _, h => by simp [routeMor] at h
  | u :: U, W, q :: ord, φ, hnd, h => by
    simp only [routeMor] at h
    split_ifs at h with hq
    obtain ⟨φ', h', rfl⟩ := Option.map_eq_some_iff.mp h
    have hq_nmem : q ∉ ord := (List.nodup_cons.mp hnd).1
    have hnd' : (ord.map fun r => if r < q then r else r - 1).Nodup := by
      refine (List.nodup_cons.mp hnd).2.map_on fun x hx y hy hxy => ?_
      have hxq : x ≠ q := fun e => hq_nmem (e ▸ hx)
      have hyq : y ≠ q := fun e => hq_nmem (e ▸ hy)
      split_ifs at hxy <;> omega
    obtain ⟨hlen, hv', hc', hs'⟩ := routeMor_spec U _ _ φ' hnd' h'
    have hW := word_split W q u hq.1 (by
      have h2 := hq.2
      rw [List.getElem?_eq_getElem hq.1] at h2
      exact Option.some.inj h2)
    have htake : (W.take q).length = q := by simp; omega
    obtain ⟨hvm, hcm, hsm⟩ := moveLeft_spec (C := C) u (W.take q) (W.drop (q + 1))
    rw [htake] at hvm hcm
    have hvm' := hvm.castSrc hW
    have hcm' := hcm.castSrc hW
    have hv₁ := hv'.shift u
    have hlen' : ord.length = U.length := by simpa using hlen
    have hfun : ∀ p < (u :: U).length, mvFun q (shiftFun (fun p =>
        (ord.map fun r => if r < q then r else r - 1).getD p 0) p) = (q :: ord).getD p 0 := by
      intro p hp
      rcases p with _ | p
      · simp [shiftFun, mvFun]
      · have hp' : p < ord.length := by simp at hp; omega
        have hmem : ord[p] ∈ ord := List.getElem_mem hp'
        have hne : ord[p] ≠ q := fun e => hq_nmem (e ▸ hmem)
        have e1 : (ord.map fun r => if r < q then r else r - 1).getD p 0 =
            if ord[p] < q then ord[p] else ord[p] - 1 := by
          rw [List.getD_eq_getElem (ord.map fun r => if r < q then r else r - 1) 0
            (by simpa using hp'), List.getElem_map]
        have e2 : (q :: ord).getD (p + 1) 0 = ord[p] := by
          rw [List.getD_cons_succ, List.getD_eq_getElem ord 0 hp']
        simp only [shiftFun, mvFun]
        rw [e1, e2]
        split_ifs <;> omega
    refine ⟨by simp [hlen'], (hvm'.comp hv₁).congr hfun, ?_, ?_⟩
    · exact (ConjBy.comp hvm' hv₁ hcm' (hc'.idTensor u)).congr hfun
    · exact IsStructural.comp (IsStructural.tensor (IsStructural.id _) hs') (hsm.castSrc hW)

/-- **The routing map of a placement is structural on the pieces of its source word.** -/
theorem isStructuralIn_routeMor {P : Fin V.pieces → Prop} : ∀ (U W : List (Fin V.pieces)) (ord : List ℕ)
    (φ : C.NMor W U), routeMor C W U ord = some φ → (∀ p ∈ W, P p) → C.IsStructuralIn P φ
  | [], W, [], φ, h, _ => by
    simp only [routeMor] at h
    split_ifs at h with hW
    subst hW
    cases h
    exact (IsStructuralIn.id _ fun p hp => absurd hp (by simp)).castSrc rfl
  | [], _, _ :: _, _, h, _ => by simp [routeMor] at h
  | _ :: _, _, [], _, h, _ => by simp [routeMor] at h
  | u :: U, W, q :: ord, φ, h, hP => by
    simp only [routeMor] at h
    split_ifs at h with hq
    obtain ⟨φ', h', rfl⟩ := Option.map_eq_some_iff.mp h
    have hu : W[q] = u := by
      have h2 := hq.2
      rw [List.getElem?_eq_getElem hq.1] at h2
      exact Option.some.inj h2
    have hW := word_split W q u hq.1 hu
    have hs' := isStructuralIn_routeMor U _ _ φ' h' fun p hp => hP p (by
      rcases List.mem_append.mp hp with h1 | h1
      · exact List.mem_of_mem_take h1
      · exact List.mem_of_mem_drop h1)
    have hsm := isStructuralIn_moveLeft (P := P) (C := C) u (W.take q) (W.drop (q + 1)) fun p hp =>
      hP p (by rw [hW]; exact hp)
    have hPu : P u := hP u (hu ▸ List.getElem_mem hq.1)
    exact IsStructuralIn.comp (IsStructuralIn.tensor (IsStructuralIn.id _ fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]
      exact hPu) hs') (hsm.castSrc hW)

end PhaseComp

namespace VerificationData
open VerShared (RouteValid gradedRoute opCoords)

variable {V : VerificationData R laws}

/-! ## Maps acting by graded routings at the verification data -/

/-- **`φ` acts on states by the graded routing `f`**: conjugation of operator coordinates, on a source word of
live pieces (on a word with a dead piece every actual map vanishes). -/
def ConjBy {W U : List (Fin V.pieces)} (φ : V.NMor W U) (f : ℕ → ℕ) : Prop :=
  V.LiveWord W → ∀ X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ,
    φ.ω * opCoords W X = opCoords U (gradedRoute W U f * X * (gradedRoute W U f)ᴴ)

/-- A routing carries a word of live pieces to a word of live pieces. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.VerShared.RouteValid.live_word {W U : List (Fin V.pieces)}
    {f : ℕ → ℕ} (hf : RouteValid W U f) (hW : V.LiveWord W) : V.LiveWord U :=
  PhaseComp.routeValid_liveWord (C := V.phaseComp) hf hW

/-- A routing comes from a word of live pieces when it goes to one: it is a bijection of the positions. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.VerShared.RouteValid.liveWord_src {W U : List (Fin V.pieces)}
    {f : ℕ → ℕ} (hf : RouteValid W U f) (hU : V.LiveWord U) : V.LiveWord W :=
  PhaseComp.routeValid_liveWord_src (C := V.phaseComp) hf hU

/-- Conjugation along routes composes. -/
theorem ConjBy.comp {W U X' : List (Fin V.pieces)} {φ : V.NMor W U} {ψ : V.NMor U X'} {f g : ℕ → ℕ}
    (hf : RouteValid W U f) (hg : RouteValid U X' g) (h₁ : ConjBy φ f) (h₂ : ConjBy ψ g) :
    ConjBy (ψ.comp φ) (fun p => f (g p)) :=
  PhaseComp.ConjBy.comp (C := V.phaseComp) hf hg h₁ h₂

/-- Conjugation along a route is preserved by changing the route off the positions. -/
theorem ConjBy.congr {W U : List (Fin V.pieces)} {φ : V.NMor W U} {f f' : ℕ → ℕ} (hc : ConjBy φ f)
    (h : ∀ p < U.length, f p = f' p) : ConjBy φ f' :=
  PhaseComp.ConjBy.congr (C := V.phaseComp) hc h

/-- The identity conjugates along the identity route. -/
theorem conjBy_id (U : List (Fin V.pieces)) {f : ℕ → ℕ} (hf : ∀ p < U.length, f p = p) :
    ConjBy (NMor.id V U) f :=
  PhaseComp.conjBy_id (C := V.phaseComp) U hf

/-- Conjugation along a route is preserved by casting the source. -/
theorem ConjBy.castSrc {W W' U : List (Fin V.pieces)} (h : W = W') {φ : V.NMor W' U} {f : ℕ → ℕ}
    (hc : ConjBy φ f) : ConjBy (NMor.castSrc V h φ) f := by
  subst h
  exact hc

/-- **The exchange of the first two letters acts by the graded exchange.** -/
theorem conjBy_swap (b a : Fin V.pieces) (rest : List (Fin V.pieces)) :
    ConjBy ((NMor.symm V b a).tensor (NMor.id V rest)) swapFun :=
  PhaseComp.conjBy_swap (C := V.phaseComp) b a rest

/-- The fibre of a neutral map is even: each entry is the parity-signed entry. -/
theorem NMor.ω_even_entry {W U : List (Fin V.pieces)} (φ : V.NMor W U) (e : ZMod 2)
    (z : Overlap.WordSiteIdx (pieceSites V.spin V.parity) U)
    (c : Overlap.WordSiteIdx (pieceSites V.spin V.parity) W) :
    φ.ω z c * sgn ℂ (e * Overlap.wordParity (pieceSites V.spin V.parity) c) =
      sgn ℂ (e * Overlap.wordParity (pieceSites V.spin V.parity) z) * φ.ω z c :=
  PhaseComp.NMor.ω_even_entry (C := V.phaseComp) φ e z c

/-- **A routing tensored with the identity of a letter in front.** -/
theorem ConjBy.idTensor (u : Fin V.pieces) {W U : List (Fin V.pieces)} {φ : V.NMor W U} {f : ℕ → ℕ}
    (hc : ConjBy φ f) : ConjBy ((NMor.id V [u]).tensor φ) (shiftFun f) :=
  PhaseComp.ConjBy.idTensor (C := V.phaseComp) u hc

/-- **`moveLeft` acts by the graded routing carrying the moved letter to the front.** -/
theorem moveLeft_spec (a : Fin V.pieces) (U W : List (Fin V.pieces)) :
    RouteValid (U ++ a :: W) (a :: (U ++ W)) (mvFun U.length) ∧
      ConjBy (NMor.moveLeft V a U W) (mvFun U.length) ∧ V.IsStructural (NMor.moveLeft V a U W) := by
  rw [← NMor.moveLeft_eq]
  obtain ⟨h₁, h₂, h₃⟩ := PhaseComp.moveLeft_spec (C := V.phaseComp) a U W
  exact ⟨h₁, h₂, isStructural_of_phaseComp h₃⟩

/-- **`moveLeft` is structural on the pieces of its words.** -/
theorem isStructuralIn_moveLeft {P : Fin V.pieces → Prop} (a : Fin V.pieces) (U W : List (Fin V.pieces))
    (hP : ∀ p ∈ U ++ a :: W, P p) : V.IsStructuralIn P (NMor.moveLeft V a U W) := by
  rw [← NMor.moveLeft_eq]
  exact isStructuralIn_of_phaseComp (PhaseComp.isStructuralIn_moveLeft (C := V.phaseComp) a U W hP)

/-- **The routing map of a placement acts by the graded routing of its positions** (Section 15): for
a list `ord` of distinct positions, `routeMor V W U ord = some φ` makes `φ` structural,
`ord` a valid routing, and `φ` acts on states by conjugation with `gradedRoute W U ord`. -/
theorem routeMor_spec (U W : List (Fin V.pieces)) (ord : List ℕ) (φ : V.NMor W U) (hnd : ord.Nodup)
    (h : routeMor V W U ord = some φ) :
    ord.length = U.length ∧ RouteValid W U (fun p => ord.getD p 0) ∧
      ConjBy φ (fun p => ord.getD p 0) ∧ V.IsStructural φ := by
  rw [← routeMor_eq] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := PhaseComp.routeMor_spec (C := V.phaseComp) U W ord φ hnd h
  exact ⟨h₁, h₂, h₃, isStructural_of_phaseComp h₄⟩

/-- **The routing map of a placement is structural on the pieces of its source word.** -/
theorem isStructuralIn_routeMor {P : Fin V.pieces → Prop} (U W : List (Fin V.pieces)) (ord : List ℕ)
    (φ : V.NMor W U) (h : routeMor V W U ord = some φ) (hP : ∀ p ∈ W, P p) : V.IsStructuralIn P φ := by
  rw [← routeMor_eq] at h
  exact isStructuralIn_of_phaseComp (PhaseComp.isStructuralIn_routeMor (C := V.phaseComp) U W ord φ h hP)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
