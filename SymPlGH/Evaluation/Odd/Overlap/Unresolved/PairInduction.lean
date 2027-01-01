module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairPeel

/-!
# Splitting off all pairs at the front of a word

Theorem 15.22 (the density is, up to order and a positive
scalar, the product of pure pair densities on these pairs and of a pure density on the factors with
lines; all spin spaces are reordered once, first the retained spaces of the pairs and then
the remaining ones).

A word whose first `2M` positions carry `M` pairs, each with a pair projection fixing `Ψ ≠ 0`
(`PairHyp` for `pairGens` at `2m`, with the odd generators of queer pairs placed in the rest of the
word), has `Ψ = (∏_m φ_m) · χ` with `χ` a vector of the rest (`peel_all`): the pairs are split off
one at a time from the front (`peel_front`); the projections of the later pairs, and the eigenvector
relations of the queer pairs already split off, pass to the tail (`pairHyp_tail`, `eigen_tail`).
No pair has exactly one odd generator, and for a pair with two the rest vector is an eigenvector of
`i C C'` with eigenvalue of square one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open scoped Kronecker
open GradedDensity (SpinIdx idxList tot)
open ShiftClock (gradPow gradPow_mul gradPow_zero)

variable {S : SiteAlphabet}

/-! ### Transfer to the tail -/

section Tail

variable {f g : Fin S.types} {v : List (Fin S.types)}

/-- Slot homogeneity at `k + 2` on `f :: g :: v` is slot homogeneity at `k` on `v`. -/
theorem slotHomAt_two {k : ℕ} {e : ZMod 2} {y : ℕ → ℕ → ℂ} :
    SlotHomAt (f :: g :: v) (k + 2) e y ↔ SlotHomAt v k e y :=
  ⟨fun ⟨h, hy⟩ => ⟨by simp at h; omega, hy⟩, fun ⟨h, hy⟩ => ⟨by simp; omega, hy⟩⟩

/-- The pair generators of a word with two front letters are the images under `Θ` of those of the
    rest. -/
theorem pairGens_two (i : ℕ) (Cs : List Gen) (hC : ∀ c ∈ Cs, SlotHomAt v c.1 1 c.2) :
    pairGens (f :: g :: v) (i + 2) (Cs.map shift2) = (ΘAlg f g v) '' pairGens v i Cs := by
  ext M
  constructor
  · rintro (⟨k, e, y, hk, hy, rfl⟩ | ⟨c, hc, rfl⟩)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have hy' := slotHomAt_two.mp hy
      refine ⟨embedH v k' e y, Or.inl ⟨k', e, y, by omega, hy', rfl⟩, ?_⟩
      exact (embedH_two hy'.1 hy'.2).symm
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨h, hy⟩ := hC c0 hc0
      exact ⟨embedH v c0.1 1 c0.2, Or.inr ⟨c0, hc0, rfl⟩, (embedH_two h hy).symm⟩
  · rintro ⟨N, (⟨k, e, y, hk, hy, rfl⟩ | ⟨c, hc, rfl⟩), rfl⟩
    · exact Or.inl ⟨k + 2, e, y, by omega, slotHomAt_two.mpr hy, (embedH_two hy.1 hy.2).symm⟩
    · obtain ⟨h, hy⟩ := hC c hc
      exact Or.inr ⟨shift2 c, List.mem_map_of_mem hc, (embedH_two h hy).symm⟩

/-- A nonzero front vector has positive spins at both front letters. -/
theorem spin_pos_of_ne {φ : FrontIdx S f g → ℂ} (hφ : φ ≠ 0) : 0 < S.spin f ∧ 0 < S.spin g := by
  obtain ⟨p, -⟩ := Function.ne_iff.mp hφ
  exact ⟨Fin.pos p.1, Fin.pos p.2⟩

/-- The algebra map `Θ` is the twisted tail embedding. -/
theorem ΘAlg_apply (Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) : ΘAlg f g v Y = Θ f g Y := rfl

/-- **The projection of a later pair passes to the tail.** -/
theorem pairHyp_tail {Ψ : SpinIdx S (f :: g :: v) → ℂ} {φ : FrontIdx S f g → ℂ}
    {χ : SpinIdx S v → ℂ} (hφ : φ ≠ 0) (hprod : ∀ a, Ψ a = φ (a.1, a.2.1) * χ a.2.2) (i : ℕ)
    (Cs : List Gen) (hC : ∀ c ∈ Cs, SlotHomAt v c.1 1 c.2)
    (P : Matrix (SpinIdx S (f :: g :: v)) (SpinIdx S (f :: g :: v)) ℂ)
    (hP : PairHyp (f :: g :: v) Ψ (pairGens (f :: g :: v) (i + 2) (Cs.map shift2)) P) :
    ∃ B, PairHyp v χ (pairGens v i Cs) B := by
  obtain ⟨hf, hg⟩ := spin_pos_of_ne hφ
  have hadj : Algebra.adjoin ℂ (pairGens (f :: g :: v) (i + 2) (Cs.map shift2)) =
      (Algebra.adjoin ℂ (pairGens v i Cs)).map (ΘAlg f g v) := by
    rw [pairGens_two i Cs hC, Algebra.adjoin_image]
  have hPm := hP.mem
  rw [hadj] at hPm
  obtain ⟨B, hB, hBP⟩ := Subalgebra.mem_map.mp hPm
  rw [ΘAlg_apply] at hBP
  subst hBP
  have hΓ := wordGrading_mul_self (f :: g :: v)
  have hev : wordGrading v * B * wordGrading v = B := by
    apply Θ_injective hf hg
    rw [← grading_Θ, ← hP.even, Matrix.mul_assoc, hΓ, Matrix.mul_one]
  have hcomm : B * wordGrading v = wordGrading v * B := by
    calc B * wordGrading v = wordGrading v * B * wordGrading v * wordGrading v := by rw [hev]
      _ = wordGrading v * B := by rw [Matrix.mul_assoc, wordGrading_mul_self, Matrix.mul_one]
  have hBhom : Algebra.Super.IsHom (totP v) 0 B :=
    isHom_of_grading (by rw [Algebra.Super.sgn_zero, one_smul, hcomm])
  refine ⟨B, ⟨hB, ?_, hcomm, ?_, ?_⟩⟩
  · apply Θ_injective hf hg
    rw [← Θ_mul, hP.idem]
  · intro y hy
    have hy' : Θ f g y ∈ Algebra.adjoin ℂ (pairGens (f :: g :: v) (i + 2) (Cs.map shift2)) := by
      rw [hadj]; exact Subalgebra.mem_map.mpr ⟨y, hy, rfl⟩
    obtain ⟨κ, hκ⟩ := hP.minimal _ hy'
    refine ⟨κ, Θ_injective hf hg ?_⟩
    rw [← Θ_mul, ← Θ_mul, hκ]
    exact (map_smul (ΘAlg f g v) κ B).symm
  · have h := hP.fix
    rw [Θ_even hBhom] at h
    have := tail_eigen hφ hprod (μ := 1) (by rw [h, one_smul])
    rwa [one_smul] at this

/-- **The eigenvector relation of a queer pair passes to the tail.** -/
theorem eigen_tail {Ψ : SpinIdx S (f :: g :: v) → ℂ} {φ : FrontIdx S f g → ℂ}
    {χ : SpinIdx S v → ℂ} (hφ : φ ≠ 0) (hprod : ∀ a, Ψ a = φ (a.1, a.2.1) * χ a.2.2)
    {c c' : Gen} (hc : SlotHomAt v c.1 1 c.2) (hc' : SlotHomAt v c'.1 1 c'.2) {μ : ℂ}
    (h : (Complex.I • (embedH (f :: g :: v) (c.1 + 2) 1 c.2 * embedH (f :: g :: v) (c'.1 + 2) 1 c'.2))
      *ᵥ Ψ = μ • Ψ) :
    (Complex.I • (embedH v c.1 1 c.2 * embedH v c'.1 1 c'.2)) *ᵥ χ = μ • χ := by
  rw [embedH_two hc.1 hc.2, embedH_two hc'.1 hc'.2] at h
  have e : Complex.I • (Θ f g (embedH v c.1 1 c.2) * Θ f g (embedH v c'.1 1 c'.2)) =
      Θ f g (Complex.I • (embedH v c.1 1 c.2 * embedH v c'.1 1 c'.2)) := by
    rw [← ΘAlg_apply, ← ΘAlg_apply, ← ΘAlg_apply, ← map_mul, ← map_smul]
  rw [e] at h
  have hhom : Algebra.Super.IsHom (totP v) 0 (Complex.I • (embedH v c.1 1 c.2 * embedH v c'.1 1 c'.2)) := by
    have := ((isHom_embedH hc.1 hc.2).mul (isHom_embedH hc'.1 hc'.2)).smul Complex.I
    rwa [show (1 + 1 : ZMod 2) = 0 by decide] at this
  rw [Θ_even hhom] at h
  exact tail_eigen hφ hprod h

end Tail

/-! ### The rest of a word after its pairs -/

/-- The word after its first `M` pairs. -/
def restW : ℕ → List (Fin S.types) → List (Fin S.types)
  | 0, u => u
  | M + 1, _ :: _ :: v => restW M v
  | _ + 1, _ => []

/-- The index tuple of the rest of the word. -/
def restIdx : (M : ℕ) → (u : List (Fin S.types)) → SpinIdx S u → SpinIdx S (restW M u)
  | 0, _, a => a
  | M + 1, _ :: _ :: v, a => restIdx M v a.2.2
  | _ + 1, [], _ => ()
  | _ + 1, [_], _ => ()

/-- The rest of a word after `M` pairs drops `2 M` sites. -/
theorem restW_eq_drop : ∀ (M : ℕ) (u : List (Fin S.types)), restW M u = u.drop (2 * M)
  | 0, u => rfl
  | M + 1, [] => by simp [restW]
  | M + 1, [_] => by simp [restW]; omega
  | M + 1, _ :: _ :: v => by
    rw [restW, restW_eq_drop M v, show 2 * (M + 1) = 2 * M + 1 + 1 by ring]
    rfl

/-- The index list of the rest index drops `2 M` entries. -/
theorem idxList_restIdx : ∀ (M : ℕ) (u : List (Fin S.types)) (a : SpinIdx S u),
    idxList (restIdx M u a) = (idxList a).drop (2 * M)
  | 0, u, a => rfl
  | M + 1, [], a => rfl
  | M + 1, [_], a => by
    show ([] : List ℕ) = List.drop (2 * (M + 1)) (idxList a)
    rw [List.drop_eq_nil_of_le (by simp [idxList]; omega)]
  | M + 1, _ :: _ :: v, a => by
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, idxList_cons, idxList_cons]
    exact idxList_restIdx M v a.2.2

/-- The slot space at the position `k` is even. -/
def EvenAt (u : List (Fin S.types)) (k : ℕ) : Prop :=
  ∃ h : k < u.length, ∀ a : Fin (S.spin u[k]), S.parity u[k] a.val = 0

/-- Two odd generators anticommute at the slot level when they sit at one position. -/
def AntiGen (u : List (Fin S.types)) (c c' : Gen) : Prop :=
  ∀ h : c.1 < u.length, c.1 = c'.1 →
    sm u[c.1] c.2 * sm u[c.1] c'.2 = -(sm u[c.1] c'.2 * sm u[c.1] c.2)

/-- Embeddings of anticommuting odd generators anticommute. -/
theorem embedH_anticomm {u : List (Fin S.types)} {c c' : Gen} (hc : OddGen u c) (hc' : OddGen u c')
    (hA : AntiGen u c c') :
    embedH u c.1 1 c.2 * embedH u c'.1 1 c'.2 = -(embedH u c'.1 1 c'.2 * embedH u c.1 1 c.2) := by
  obtain ⟨h, hs, -⟩ := hc
  obtain ⟨h', hs', -⟩ := hc'
  by_cases hk : c.1 = c'.1
  · obtain ⟨k, y⟩ := c
    obtain ⟨k', y'⟩ := c'
    simp only at hk h h' hs hs' ⊢
    subst hk
    rw [embedH_mul_same u k h, embedH_mul_same u k h]
    have hn : sm u[k] (nmul u[k] y y') = sm u[k] ((-1 : ℂ) • nmul u[k] y' y) := by
      rw [sm_nmul, show sm u[k] ((-1 : ℂ) • nmul u[k] y' y) = (-1 : ℂ) • sm u[k] (nmul u[k] y' y) by
        ext a b; simp [sm], sm_nmul, hA h rfl]
      simp
    rw [embedH_congr u k h hn, embedH_smul _ _ _ u k h]
    simp
  · rw [embedH_comm u c.1 c'.1 h h' hk hs hs', mul_one, Algebra.Super.sgn_one, neg_one_smul]

/-! ### Splitting off all pairs -/

/-- The shift of a generator by `n` positions. -/
def shiftBy (n : ℕ) (c : Gen) : Gen := (n + c.1, c.2)

/-- The rest word after `2M` letters at `r` is the word at `2M + r`. -/
theorem getElem_restW {M : ℕ} {u : List (Fin S.types)} {r : ℕ} (h : r < (restW M u).length) :
    ∃ h' : 2 * M + r < u.length, (restW M u)[r] = u[2 * M + r] := by
  have e := restW_eq_drop M u
  have h1 : r < (u.drop (2 * M)).length := by rw [← e]; exact h
  refine ⟨by simp at h1; omega, ?_⟩
  rw [List.getElem_of_eq e h, List.getElem_drop]

/-- An odd generator of the rest word shifts to an odd generator of the word. -/
theorem oddGen_restW {M : ℕ} {u : List (Fin S.types)} {c : Gen} (h : OddGen (restW M u) c) :
    OddGen u (shiftBy (2 * M) c) := by
  obtain ⟨hk, hs, hsq⟩ := h
  obtain ⟨h', e⟩ := getElem_restW hk
  refine ⟨h', ?_, ?_⟩
  · change SlotHom u[2 * M + c.1] 1 c.2; rw [← e]; exact hs
  · change sm u[2 * M + c.1] c.2 * sm u[2 * M + c.1] c.2 = 1; rw [← e]; exact hsq

/-- Anticommuting generators of the rest word shift to anticommuting generators of the word. -/
theorem antiGen_restW {M : ℕ} {u : List (Fin S.types)} {c c' : Gen} (hk : c.1 < (restW M u).length)
    (h : AntiGen (restW M u) c c') : AntiGen u (shiftBy (2 * M) c) (shiftBy (2 * M) c') := by
  intro h1 h2
  obtain ⟨h', e⟩ := getElem_restW hk
  change sm u[2 * M + c.1] c.2 * sm u[2 * M + c.1] c'.2 =
    -(sm u[2 * M + c.1] c'.2 * sm u[2 * M + c.1] c.2)
  rw [← e]
  exact h hk (by simp [shiftBy] at h2; omega)

/-- Evenness at a shifted position is evenness in the rest word. -/
theorem evenAt_two {f g : Fin S.types} {v : List (Fin S.types)} {k : ℕ} :
    EvenAt (f :: g :: v) (k + 2) ↔ EvenAt v k :=
  ⟨fun ⟨h, hy⟩ => ⟨by simp at h; omega, hy⟩, fun ⟨h, hy⟩ => ⟨by simp; omega, hy⟩⟩

/-- Reading the index list of `f :: g :: v` at `k + 2` reads that of `v` at `k`. -/
theorem getD_idxList_two {f g : Fin S.types} {v : List (Fin S.types)} (a : SpinIdx S (f :: g :: v))
    (k : ℕ) : (idxList a).getD (k + 2) 0 = (idxList a.2.2).getD k 0 := by
  rw [idxList_cons, idxList_cons, List.getD_cons_succ, List.getD_cons_succ]

/-- **All pairs split off** (Lemma 15.21, the claim, on the reordered word). -/
theorem peel_all : ∀ (M : ℕ) (u : List (Fin S.types)) (Ψ : SpinIdx S u → ℂ), Ψ ≠ 0 →
    2 * M ≤ u.length →
    ∀ (P : Fin M → Matrix (SpinIdx S u) (SpinIdx S u) ℂ) (Cs : Fin M → List Gen)
      (E : List (Gen × Gen × ℂ)),
    (∀ m, ∀ c ∈ Cs m, OddGen (restW M u) c) →
    (∀ m, (Cs m).length ≤ 2) →
    (∀ (m : Fin M) c c', Cs m = [c, c'] →
      AntiGen (restW M u) c c' ∧ EvenAt u (2 * (m : ℕ)) ∧ EvenAt u (2 * (m : ℕ) + 1)) →
    (∀ m : Fin M, PairHyp u Ψ (pairGens u (2 * (m : ℕ)) ((Cs m).map (shiftBy (2 * M)))) (P m)) →
    (∀ e ∈ E, OddGen (restW M u) e.1 ∧ OddGen (restW M u) e.2.1) →
    (∀ e ∈ E, (Complex.I • (embedH u (2 * M + e.1.1) 1 e.1.2 * embedH u (2 * M + e.2.1.1) 1 e.2.1.2))
      *ᵥ Ψ = e.2.2 • Ψ) →
    (∀ m, (Cs m).length ≠ 1) ∧
    ∃ (Φ : Fin M → ℕ → ℕ → ℂ) (χ : SpinIdx S (restW M u) → ℂ),
      (∀ a, Ψ a = (∏ m : Fin M, Φ m ((idxList a).getD (2 * (m : ℕ)) 0)
        ((idxList a).getD (2 * (m : ℕ) + 1) 0)) * χ (restIdx M u a)) ∧
      (∀ e ∈ E, (Complex.I • (embedH (restW M u) e.1.1 1 e.1.2 *
        embedH (restW M u) e.2.1.1 1 e.2.1.2)) *ᵥ χ = e.2.2 • χ) ∧
      (∀ (m : Fin M) c c', Cs m = [c, c'] → ∃ μ : ℂ, μ * μ = 1 ∧
        (Complex.I • (embedH (restW M u) c.1 1 c.2 * embedH (restW M u) c'.1 1 c'.2)) *ᵥ χ = μ • χ)
  | 0, u, Ψ, _, _, _, _, E, _, _, _, _, _, hE => by
    refine ⟨fun m => m.elim0, fun m => m.elim0, Ψ, fun a => by simp [restIdx], ?_,
      fun m => m.elim0⟩
    intro e he
    have := hE e he
    simp only [mul_zero, zero_add] at this
    exact this
  | M + 1, [], _, _, hlen, _, _, _, _, _, _, _, _, _ => absurd hlen (by simp)
  | M + 1, [_], _, _, hlen, _, _, _, _, _, _, _, _, _ => absurd hlen (by simp; omega)
  | M + 1, f :: g :: v, Ψ, hΨ, hlen, P, Cs, E, hodd, hshort, hq, hP, hEodd, hE => by
    classical
    have hodd' : ∀ m, ∀ c ∈ Cs m, OddGen (restW M v) c := hodd
    -- the front pair
    set Cs0 := (Cs 0).map (shiftBy (2 * M)) with hCs0
    have hC0 : ∀ c ∈ Cs0, OddGen v c := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact oddGen_restW (hodd' 0 d hd)
    have hq0 : ∀ c c', Cs0 = [c, c'] → Cm v c * Cm v c' = -(Cm v c' * Cm v c) ∧
        (∀ a : Fin (S.spin f), S.parity f a.val = 0) ∧ (∀ a : Fin (S.spin g), S.parity g a.val = 0) := by
      intro c c' h
      rcases hcs : Cs 0 with _ | ⟨d, _ | ⟨d', _ | ⟨d'', l⟩⟩⟩
      · rw [hCs0, hcs] at h; simp at h
      · rw [hCs0, hcs] at h; simp at h
      · rw [hCs0, hcs] at h
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hA, ⟨_, he0⟩, ⟨_, he1⟩⟩ := hq 0 d d' hcs
        have hd := hodd' 0 d (by rw [hcs]; simp)
        have hd' := hodd' 0 d' (by rw [hcs]; simp)
        exact ⟨embedH_anticomm (oddGen_restW hd) (oddGen_restW hd') (antiGen_restW hd.1 hA),
          he0, he1⟩
      · have := hshort 0; rw [hcs] at this; simp at this
    have hP0 : PairHyp (f :: g :: v) Ψ (pairGens (f :: g :: v) 0 (Cs0.map shift2)) (P 0) := by
      have e1 : Cs0.map shift2 = (Cs 0).map (shiftBy (2 * (M + 1))) := by
        rw [hCs0, List.map_map]
        refine List.map_congr_left fun c _ => ?_
        simp only [Function.comp_apply, shift2, shiftBy]
        congr 1; ring
      rw [e1]
      simpa using hP 0
    obtain ⟨hlen0, φ, χ0, hφ, hprod, hJ0⟩ :=
      peel_front hΨ Cs0 hC0 (by rw [hCs0, List.length_map]; exact hshort 0) hq0 (P 0) hP0
    have hχ0 : χ0 ≠ 0 := by
      intro h0; apply hΨ; funext a; rw [hprod, h0]; simp
    -- the later pairs on the tail
    have hBex : ∀ j : Fin M, ∃ B, PairHyp v χ0
        (pairGens v (2 * j) ((Cs j.succ).map (shiftBy (2 * M)))) B := by
      intro j
      apply pairHyp_tail hφ hprod (2 * j) ((Cs j.succ).map (shiftBy (2 * M)))
        (fun c hc => by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
          have := oddGen_restW (hodd' j.succ d hd)
          exact ⟨this.1, this.2.1⟩) (P j.succ)
      have e1 : ((Cs j.succ).map (shiftBy (2 * M))).map shift2 =
          (Cs j.succ).map (shiftBy (2 * (M + 1))) := by
        rw [List.map_map]
        refine List.map_congr_left fun c _ => ?_
        simp only [Function.comp_apply, shift2, shiftBy]
        congr 1; ring
      rw [e1]
      have h := hP j.succ
      rwa [Fin.val_succ, show 2 * ((j : ℕ) + 1) = 2 * j + 2 by ring] at h
    choose B hB using hBex
    -- the relation of the front pair, if queer
    have hF : ∃ F : List (Gen × Gen × ℂ),
        (∀ e ∈ F, OddGen (restW M v) e.1 ∧ OddGen (restW M v) e.2.1) ∧
        (∀ e ∈ F, (Complex.I • (embedH v (2 * M + e.1.1) 1 e.1.2 * embedH v (2 * M + e.2.1.1) 1 e.2.1.2))
          *ᵥ χ0 = e.2.2 • χ0) ∧
        (∀ d d', Cs 0 = [d, d'] → ∃ μ : ℂ, μ * μ = 1 ∧ (d, d', μ) ∈ F) := by
      rcases hcs : Cs 0 with _ | ⟨d, _ | ⟨d', _ | ⟨d'', l⟩⟩⟩
      · exact ⟨[], by simp, by simp, by simp⟩
      · exact ⟨[], by simp, by simp, by simp⟩
      · obtain ⟨μ, hμ, hrel⟩ := hJ0 (shiftBy (2 * M) d) (shiftBy (2 * M) d')
          (by rw [hCs0, hcs]; rfl)
        refine ⟨[(d, d', μ)], ?_, ?_, ?_⟩
        · intro e he
          rw [List.mem_singleton.mp he]
          exact ⟨hodd' 0 d (by rw [hcs]; simp), hodd' 0 d' (by rw [hcs]; simp)⟩
        · intro e he
          rw [List.mem_singleton.mp he]
          exact hrel
        · intro x x' hx
          simp only [List.cons.injEq, and_true] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact ⟨μ, hμ, List.mem_singleton_self _⟩
      · have := hshort 0; rw [hcs] at this; simp at this
    obtain ⟨F, hFodd, hFrel, hFmem⟩ := hF
    have hErel' : ∀ e ∈ E, (Complex.I • (embedH v (2 * M + e.1.1) 1 e.1.2 *
        embedH v (2 * M + e.2.1.1) 1 e.2.1.2)) *ᵥ χ0 = e.2.2 • χ0 := by
      intro e he
      obtain ⟨ho1, ho2⟩ := hEodd e he
      have h1 := oddGen_restW (M := M) (u := v) ho1
      have h2 := oddGen_restW (M := M) (u := v) ho2
      have h := hE e he
      rw [show 2 * (M + 1) + e.1.1 = 2 * M + e.1.1 + 2 by ring,
        show 2 * (M + 1) + e.2.1.1 = 2 * M + e.2.1.1 + 2 by ring] at h
      exact eigen_tail (c := shiftBy (2 * M) e.1) (c' := shiftBy (2 * M) e.2.1) hφ hprod
        ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩ h
    obtain ⟨hlen', Φ', χ, hprod', hErelOut, hJ'⟩ :=
      peel_all M v χ0 hχ0 (by simp at hlen; omega) B (fun j => Cs j.succ) (F ++ E)
        (fun j => hodd' j.succ) (fun j => hshort j.succ)
        (fun j c c' h => by
          obtain ⟨hA, he0, he1⟩ := hq j.succ c c' h
          rw [Fin.val_succ, show 2 * ((j : ℕ) + 1) = 2 * j + 2 by ring] at he0
          rw [Fin.val_succ, show 2 * ((j : ℕ) + 1) + 1 = 2 * j + 1 + 2 by ring] at he1
          exact ⟨hA, evenAt_two.mp he0, evenAt_two.mp he1⟩)
        hB
        (fun e he => by
          rcases List.mem_append.mp he with he | he
          · exact hFodd e he
          · exact hEodd e he)
        (fun e he => by
          rcases List.mem_append.mp he with he | he
          · exact hFrel e he
          · exact hErel' e he)
    let Φ0 : ℕ → ℕ → ℂ := fun i k =>
      if h : i < S.spin f ∧ k < S.spin g then φ (⟨i, h.1⟩, ⟨k, h.2⟩) else 0
    refine ⟨fun m => Fin.cases (by rw [hCs0, List.length_map] at hlen0; exact hlen0)
      (fun j => hlen' j) m, Fin.cons Φ0 Φ', χ, ?_, ?_, ?_⟩
    · intro a
      have h0 : Φ0 ((idxList a).getD 0 0) ((idxList a).getD 1 0) = φ (a.1, a.2.1) := by
        simp only [Φ0, idxList_cons a, idxList_cons a.2, List.getD_cons_zero, List.getD_cons_succ,
          a.1.isLt, a.2.1.isLt, and_self, ↓reduceDIte]
      have hs : ∀ j : Fin M, Φ' j ((idxList a).getD (2 * ((j : ℕ) + 1)) 0)
          ((idxList a).getD (2 * ((j : ℕ) + 1) + 1) 0) =
          Φ' j ((idxList a.2.2).getD (2 * (j : ℕ)) 0) ((idxList a.2.2).getD (2 * (j : ℕ) + 1) 0) := by
        intro j
        rw [show 2 * ((j : ℕ) + 1) = 2 * j + 2 by ring, show 2 * (j : ℕ) + 2 + 1 = 2 * j + 1 + 2 by ring,
          getD_idxList_two, getD_idxList_two]
      have hP1 : (∏ m : Fin (M + 1), (Fin.cons Φ0 Φ' : Fin (M + 1) → ℕ → ℕ → ℂ) m
          ((idxList a).getD (2 * (m : ℕ)) 0) ((idxList a).getD (2 * (m : ℕ) + 1) 0)) =
          φ (a.1, a.2.1) * ∏ j : Fin M, Φ' j ((idxList a.2.2).getD (2 * (j : ℕ)) 0)
            ((idxList a.2.2).getD (2 * (j : ℕ) + 1) 0) := by
        rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.val_zero, mul_zero, zero_add, h0]
        congr 1
      rw [hP1, hprod, hprod' a.2.2, mul_assoc]
      rfl
    · intro e he
      exact hErelOut e (List.mem_append_right F he)
    · intro m c c' h
      induction m using Fin.cases with
      | zero =>
        obtain ⟨μ, hμ, hmem⟩ := hFmem c c' h
        have hr := hErelOut _ (List.mem_append_left E hmem)
        exact ⟨μ, hμ, hr⟩
      | succ j => exact hJ' j c c' h

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
