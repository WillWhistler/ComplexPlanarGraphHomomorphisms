module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.WordPerm
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestDoubling
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledDensity

/-!
# The graded density of a product state on the word

The proof of Theorem 15.22: for the support one starts with the tensor of the projected ket
densities; the density of an ordered graded product is the product of its **even** densities: moving each
homogeneous bra to its ket, the sign of permuting the spinors occurs again in the dual permutation, and
the remaining action is conjugation by the graded place permutation, so these are precisely the vectors
in the matrix-algebra tensor order, both products being carried to the order of the word by graded
permutations.

**Theorem** (`exists_wordDensity`). For spinors with actual densities and a block list covering a
word, there is an actual vector `V` of the word (in the algebra coordinates `⊗ H_i`) whose
coordinate at the matrix unit of the rows `s` and the columns `s'` is a nonzero constant times
`(-1)^{T(s,s')} a(s) conj a(s')`, `a` the product state and `T` the exponent of the graded
identification `⊗ End(S_i) ≅ End(⊗ S_i)` (the same for every block list). The plane construction:
the block densities side by side in the order of the blocks (`exists_blockProduct`), then carried to
the order of the word by graded exchanges (`WordPerm.exists_sortPerm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace WordDensity

open Moves Koszul WordPerm Doubling GradedDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The row index of a site read at a position. -/
def rowOf : Option (SiteAt S) → ℕ
  | some e => e.2.1.val
  | none => 0

/-- The column index of a site read at a position. -/
def colOf : Option (SiteAt S) → ℕ
  | some e => e.2.2.val
  | none => 0

/-- The parity of the row index of a site read at a position. -/
def rowPar : Option (SiteAt S) → ZMod 2
  | some e => S.parity e.1 e.2.1.val
  | none => 0

/-- The parity of the column index of a site read at a position. -/
def colPar : Option (SiteAt S) → ZMod 2
  | some e => S.parity e.1 e.2.2.val
  | none => 0

/-- The parity of a placed site is the sum of its row and column parities. -/
theorem parF_eq (o : Option (SiteAt S)) : parF o = rowPar o + colPar o := by
  cases o with
  | none => simp [parF, rowPar, colPar]
  | some e => rfl

/-- The site at a position of a concatenated word is read in the part whose position list contains
    it. -/
theorem atPos_append : ∀ (l₁ l₂ : List ℕ) (U₁ U₂ : List (Fin S.types)), l₁.length = U₁.length →
    ∀ (y : WordSiteIdx S (U₁ ++ U₂)) (p : ℕ),
    atPos (l₁ ++ l₂) (U₁ ++ U₂) y p =
      if p ∈ l₁ then atPos l₁ U₁ (siteAppendEquiv S U₁ U₂ y).1 p
      else atPos l₂ U₂ (siteAppendEquiv S U₁ U₂ y).2 p
  | [], _, [], _, _, _, _ => by simp; rfl
  | [], _, _ :: _, _, h, _, _ => absurd h (by simp)
  | _ :: _, _, [], _, h, _, _ => absurd h (by simp)
  | x :: l₁, l₂, t :: U₁, U₂, h, y, p => by
    have ih := atPos_append l₁ l₂ U₁ U₂ (by simpa using h) y.2 p
    change (if p = x then some ⟨t, y.1⟩ else atPos (l₁ ++ l₂) (U₁ ++ U₂) y.2 p) =
      if p ∈ x :: l₁ then (if p = x then some ⟨t, y.1⟩ else
        atPos l₁ U₁ (siteAppendEquiv S U₁ U₂ y.2).1 p)
      else atPos l₂ U₂ (siteAppendEquiv S U₁ U₂ y.2).2 p
    rw [ih]
    by_cases hx : p = x
    · simp [hx]
    · by_cases hl : p ∈ l₁ <;> simp [hx, hl]

/-- A vector read through positions moves along an equality of words. -/
theorem transfer {conj : L.K →+* L.K} (P : ActualCollection L S conj) (l : List ℕ)
    (F : (ℕ → Option (SiteAt S)) → L.K) {U U' : List (Fin S.types)} (h : U = U')
    (hv : ∃ v ∈ P.actual [] U, ∃ c : L.K, c ≠ 0 ∧ ∀ y, v y () = c * F (atPos l U y)) :
    ∃ v ∈ P.actual [] U', ∃ c : L.K, c ≠ 0 ∧ ∀ y, v y () = c * F (atPos l U' y) := by
  subst h; exact hv

/-- The positions of `β :: bl` are those of `β` followed by those of `bl`. -/
theorem positions_cons {m : ℕ} (β : Block m) (bl : List (Block m)) :
    positions (β :: bl) = β.2 ++ positions bl := by
  simp [positions]

/-- A position of a block of the list is a position of the list. -/
theorem mem_positions {m : ℕ} {β : Block m} {bl : List (Block m)} (hβ : β ∈ bl) {p : ℕ}
    (hp : p ∈ β.2) : p ∈ positions bl :=
  List.mem_flatMap.mpr ⟨β, hβ, hp⟩

/-- **Block vectors side by side**: the tensor product of actual vectors on the blocks, in the
order of the blocks, read through the positions. -/
theorem exists_blockProduct {conj : L.K →+* L.K} (P : ActualCollection L S conj) {m : ℕ}
    (Wb : Block m → List (Fin S.types)) (G : Block m → (ℕ → Option (SiteAt S)) → L.K) :
    ∀ bl : List (Block m), (positions bl).Nodup →
    (∀ β ∈ bl, β.2.length = (Wb β).length ∧
      (∀ φ ψ : ℕ → Option (SiteAt S), (∀ p ∈ β.2, φ p = ψ p) → G β φ = G β ψ) ∧
      ∃ v ∈ P.actual [] (Wb β), ∃ c : L.K, c ≠ 0 ∧ ∀ y, v y () = c * G β (atPos β.2 _ y)) →
    ∃ v ∈ P.actual [] (bl.flatMap Wb), ∃ c : L.K, c ≠ 0 ∧
      ∀ y, v y () = c * (bl.map fun β => G β (atPos (positions bl) _ y)).prod
  | [], _, _ => ⟨(1 : SiteTensor L S [] []), P.id_mem [], 1, one_ne_zero, fun y => by simp; rfl⟩
  | β :: bl, nd, h => by
    have nd' : (β.2 ++ positions bl).Nodup := by rw [← positions_cons]; exact nd
    obtain ⟨hlen, loc, vβ, hvβ, cβ, hcβ, hβ⟩ := h β List.mem_cons_self
    obtain ⟨vr, hvr, cr, hcr, hr⟩ := exists_blockProduct P Wb G bl (List.nodup_append.mp nd').2.1
      fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
    have hw : (siteKron vβ vr : SiteTensor L S ([] ++ []) (Wb β ++ bl.flatMap Wb)) ∈
        P.actual [] (Wb β ++ bl.flatMap Wb) := P.tensor_mem _ _ hvβ hvr
    have key := transfer P (β.2 ++ positions bl)
      (fun φ => ((β :: bl).map fun γ => G γ φ).prod)
      (show Wb β ++ bl.flatMap Wb = (β :: bl).flatMap Wb by rw [List.flatMap_cons])
      ⟨siteKron vβ vr, hw, cβ * cr, mul_ne_zero hcβ hcr, fun y => ?_⟩
    · rw [positions_cons]
      exact key
    · have happ := atPos_append β.2 (positions bl) _ _ hlen y
      have disj : ∀ γ ∈ bl, ∀ p ∈ γ.2, p ∉ β.2 := by
        intro γ hγ p hp hpβ
        exact (List.nodup_append.mp nd').2.2 p hpβ p (mem_positions hγ hp) rfl
      change vβ (siteAppendEquiv S (Wb β) (bl.flatMap Wb) y).1 () *
        vr (siteAppendEquiv S (Wb β) (bl.flatMap Wb) y).2 () = _
      rw [hβ, hr, List.map_cons, List.prod_cons]
      have e1 : G β (atPos (β.2 ++ positions bl) _ y) =
          G β (atPos β.2 _ (siteAppendEquiv S (Wb β) (bl.flatMap Wb) y).1) := by
        refine loc _ _ fun p hp => ?_
        rw [happ]; simp [hp]
      have e2 : (bl.map fun γ => G γ (atPos (β.2 ++ positions bl) _ y)) =
          bl.map fun γ => G γ (atPos (positions bl) _
            (siteAppendEquiv S (Wb β) (bl.flatMap Wb) y).2) := by
        refine List.map_congr_left fun γ hγ => ?_
        refine (h γ (List.mem_cons_of_mem _ hγ)).2.1 _ _ fun p hp => ?_
        rw [happ]; simp [disj γ hγ p hp]
      rw [e1, e2]
      ring

/-! ### Rows, columns and parities read through positions -/

/-- For a duplicate-free position list, the left and right letters and the parities of the density
    vector are read off position by position. -/
theorem left_eq_map : ∀ (l : List ℕ) (U : List (Fin S.types)), l.Nodup → l.length = U.length →
    ∀ y : WordSiteIdx S U,
    densityVector.left y = l.map (fun p => rowOf (atPos l U y p)) ∧
    densityVector.right y = l.map (fun p => colOf (atPos l U y p)) ∧
    l.map (fun p => rowPar (atPos l U y p)) = letterParities S U (densityVector.left y) ∧
    l.map (fun p => colPar (atPos l U y p)) = letterParities S U (densityVector.right y)
  | [], [], _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | [], _ :: _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, h, _ => absurd h (by simp)
  | x :: l, t :: U, nd, h, y => by
    have hx : x ∉ l := (List.nodup_cons.mp nd).1
    obtain ⟨i1, i2, i3, i4⟩ := left_eq_map l U (List.nodup_cons.mp nd).2 (by simpa using h) y.2
    have hrest : ∀ p ∈ l, atPos (x :: l) (t :: U) y p = atPos l U y.2 p := by
      intro p hp
      have hne : p ≠ x := fun (e : p = x) => hx (e ▸ hp)
      rw [atPos_cons]; simp [hne]
    have hx' : atPos (x :: l) (t :: U) y x = some ⟨t, y.1⟩ := by rw [atPos_cons]; simp
    have m1 : ∀ (g : Option (SiteAt S) → ℕ), l.map (fun p => g (atPos (x :: l) (t :: U) y p)) =
        l.map (fun p => g (atPos l U y.2 p)) :=
      fun g => List.map_congr_left fun p hp => by rw [hrest p hp]
    have m2 : ∀ (g : Option (SiteAt S) → ZMod 2), l.map (fun p => g (atPos (x :: l) (t :: U) y p)) =
        l.map (fun p => g (atPos l U y.2 p)) :=
      fun g => List.map_congr_left fun p hp => by rw [hrest p hp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, hx', m1, ← i1]; rfl
    · rw [List.map_cons, hx', m1, ← i2]; rfl
    · rw [List.map_cons, hx', m2, i3]; rfl
    · rw [List.map_cons, hx', m2, i4]; rfl

/-- The density of a spinor read through the positions of its block. -/
def densG (spinors : SpinorList L S) (conj : L.K →+* L.K) (k : Fin spinors.size)
    (ps : List ℕ) (φ : ℕ → Option (SiteAt S)) : L.K :=
  spinors.coeff k (ps.map fun p => rowOf (φ p)) * conj (spinors.coeff k (ps.map fun p => colOf (φ p))) *
    signOf L (tauR (fun p => rowPar (φ p)) (fun p => colPar (φ p)) ps)

/-- The placed density depends only on the placements at its positions. -/
theorem densG_congr (spinors : SpinorList L S) (conj : L.K →+* L.K) (k : Fin spinors.size)
    (ps : List ℕ) (φ ψ : ℕ → Option (SiteAt S)) (h : ∀ p ∈ ps, φ p = ψ p) :
    densG spinors conj k ps φ = densG spinors conj k ps ψ := by
  unfold densG
  have tc : ∀ (q₁ q₂ r₁ r₂ : ℕ → ZMod 2), (∀ p ∈ ps, q₁ p = q₂ p) → (∀ p ∈ ps, r₁ p = r₂ p) →
      tauR q₁ r₁ ps = tauR q₂ r₂ ps := by
    intro q₁ q₂ r₁ r₂ hq hr
    rw [← densityExponent_map, ← densityExponent_map, List.map_congr_left hq,
      List.map_congr_left hr]
  rw [List.map_congr_left (fun p hp => congrArg rowOf (h p hp)),
    List.map_congr_left (fun p hp => congrArg colOf (h p hp)),
    tc _ _ _ _ (fun p hp => congrArg rowPar (h p hp)) (fun p hp => congrArg colPar (h p hp))]

/-- The density vector of a spinor is its placed density at any duplicate-free positions of the
    right length. -/
theorem densityVector_atPos (spinors : SpinorList L S) (conj : L.K →+* L.K) (k : Fin spinors.size)
    (ps : List ℕ) (nd : ps.Nodup) (hlen : ps.length = (spinors.sites k).length)
    (y : WordSiteIdx S (spinors.sites k)) :
    densityVector spinors conj k y () =
      densG spinors conj k ps (atPos ps (spinors.sites k) y) := by
  obtain ⟨i1, i2, i3, i4⟩ := left_eq_map ps (spinors.sites k) nd hlen y
  unfold densityVector densG
  rw [Matrix.of_apply, ← i3, ← i4, densityExponent_map, ← i1, ← i2]

/-! ### Cardinalities -/

/-- The number of indices of a word is the product of the squared spins. -/
theorem card_wordSiteIdx : ∀ U : List (Fin S.types),
    Fintype.card (WordSiteIdx S U) = (U.map fun t => S.spin t * S.spin t).prod
  | [] => rfl
  | t :: U => by
    change Fintype.card (SiteIdx S t × WordSiteIdx S U) = _
    rw [Fintype.card_prod, card_wordSiteIdx U, Fintype.card_prod, Fintype.card_fin]
    simp

end WordDensity

end SymPlGH.Evaluation.Odd.Overlap
