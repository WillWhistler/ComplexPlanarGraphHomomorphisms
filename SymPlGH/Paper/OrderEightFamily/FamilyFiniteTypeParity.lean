module

public import SymPlGH.Paper.OrderEightFamily.FamilyFiniteTypeThird
public import SymPlGH.Paper.OrderEight.PlanarStrandsPlane

/-!
# The thirty-two matrices: the parity of `t₃ + 2 t₄` on plane multigraphs

Let `G` be a plane multigraph, `x` a solution of `Lap x = l o` and `y₁, y₂, y₃` in the radical
`S_l` of `P_l(r, s) = P(r, s) + l ⟨o, r ∘ s⟩`. Then `t₃ + 2 t₄ ≡ 0 (mod 4)`, with
`t₃ = |δy₁ ∩ δy₂ ∩ δy₃|` and `t₄ = |δx ∩ δy₁ ∩ δy₂ ∩ δy₃|`.

The proof uses the left-right paths (strands) of a drawing. For harmonic `r, s`,
`|δx ∩ δr ∩ δs| ≡ l ⟨o, r ∘ s⟩ (mod 2)`, by expanding the product over the ends of each edge; as
`|δr ∩ δs|` is even, the set `K` of the edges outside `δx` has `|K ∩ δr ∩ δs| ≡ l ⟨o, r ∘ s⟩`.
Write the cuts of harmonic vectors through sets of strands. Then
`P_l(r, s) = ½ |δr ∩ δs| + |K ∩ δr ∩ δs|` is the cut form of the graph of strands with the
weight `A'(P, P') = ½ cr(P, P') + cr_K(P, P') mod 2`, where `cr` counts the edges at which the two
strands cross and `cr_K` those of them in `K`. So the strand sets of the vectors of `S_l` are in
the kernel of the Laplacian of `A'`. Finally `t₄ = t₃ - |K ∩ X|`, `X = δy₁ ∩ δy₂ ∩ δy₃`, `t₃` is
even, and `½ t₃ + |K ∩ X| ≡ ∑ A'(P, P') (z_P + z_{P'})(z'_P + z'_{P'})(z''_P + z''_{P'})`, which
vanishes on the kernel. The argument is the same for `l = 0` and `l = 1`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open PlanarCounting.Statement SymPlGH.Paper.OrderEight Finset
open scoped Classical

/-! ### Weighted counts of the pairs of branches -/

section Weighted

variable {E S : Type} [Fintype E] [Fintype S] (b₁ b₂ : E → S) (w : E → ZMod 2)

/-- The sum of the weights `w e` over the edges whose ordered pair of branches is `p`. -/
noncomputable def weightedPairs (p : S × S) : ZMod 2 :=
  ∑ ed, if (b₁ ed, b₂ ed) = p then w ed else 0

theorem sum_weighted_eq (f : S → S → ZMod 2) :
    ∑ ed, w ed * f (b₁ ed) (b₂ ed) = ∑ p : S × S, weightedPairs b₁ b₂ w p * f p.1 p.2 := by
  simp only [weightedPairs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ed _ => ?_
  rw [Finset.sum_eq_single (b₁ ed, b₂ ed)]
  · simp
  · intro p _ hp
    simp [Ne.symm hp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The weighted number of crossings of two strands, `cr_w(P, P')` modulo `2`. -/
noncomputable def crossWeight (P P' : S) : ZMod 2 :=
  weightedPairs b₁ b₂ w (P, P') + weightedPairs b₁ b₂ w (P', P)

omit [Fintype S] in
theorem crossWeight_symm (P P' : S) : crossWeight b₁ b₂ w P P' = crossWeight b₁ b₂ w P' P :=
  add_comm _ _

/-- A weighted sum over the edges of a symmetric function of the two branches, vanishing on the
diagonal, is a sum over unordered pairs of strands. -/
theorem sum_weighted_lt [LinearOrder S] (f : S → S → ZMod 2) (hsymm : ∀ P P', f P P' = f P' P)
    (hdiag : ∀ P, f P P = 0) :
    ∑ ed, w ed * f (b₁ ed) (b₂ ed) =
      ∑ p ∈ univ.filter (fun p : S × S => p.1 < p.2), crossWeight b₁ b₂ w p.1 p.2 * f p.1 p.2 := by
  rw [sum_weighted_eq, sum_pairs_split (fun p : S × S => weightedPairs b₁ b₂ w p * f p.1 p.2)]
  have hd : ∑ P : S, weightedPairs b₁ b₂ w (P, P) * f (P, P).1 (P, P).2 = 0 :=
    Finset.sum_eq_zero fun P _ => by simp [hdiag]
  rw [hd, add_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases p with ⟨a, b⟩
  simp only [crossWeight, Prod.swap_prod_mk, hsymm b a]
  ring

end Weighted

/-! ### Half counts -/

theorem zmod2_eq_of_iff : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide

theorem half_cast_eq_zero_iff {n : ℕ} (hn : Even n) : ((n / 2 : ℕ) : ZMod 2) = 0 ↔ 4 ∣ n := by
  obtain ⟨m, rfl⟩ := hn
  rw [show (m + m) / 2 = m by omega, ZMod.natCast_eq_zero_iff_even]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, by omega⟩
  · rintro ⟨c, hc⟩; exact ⟨c, by omega⟩

theorem zmod2_and_not_iff : ∀ a b : ZMod 2, (b = 1 ∧ ¬ a = 1) ↔ (1 + a) * b = 1 := by decide

theorem cube_local (a b c d e f : ZMod 2) :
    (a + b) * (c + d) * (e + f) =
      (a * c + b * d) * (e + f) + (a * e + b * f) * (c + d) + (c * e + d * f) * (a + b) := by
  revert a b c d e f; decide

section Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : MultiGraph V E}

variable (G) in
/-- `|δx ∩ δr ∩ δs| ≡ l ⟨o, r ∘ s⟩ (mod 2)` for `Lap x = l o` and harmonic `r, s`. -/
theorem sum_cutVec_three {l : ZMod 2} {x r s : V → ZMod 2} (hx : IsLapSolution G l x)
    (hr : IsHarmonic G r) (hs : IsHarmonic G s) :
    ∑ ed, cutVec G x ed * cutVec G r ed * cutVec G s ed =
      l * OrderEight.inner (degParity G) (r * s) := by
  have h1 := cutBilinear_harmonic G hs (x * r)
  have h2 := cutBilinear_harmonic G hr (x * s)
  have h3 : cutBilinear G (r * s) x = l * OrderEight.inner (degParity G) (r * s) := by
    rw [← inner_laplacian, hx, inner_smul_degParity, OrderEight.inner_comm]
  have h : ∑ ed, cutVec G x ed * cutVec G r ed * cutVec G s ed =
      cutBilinear G (x * r) s + cutBilinear G (x * s) r + cutBilinear G (r * s) x := by
    simp only [cutBilinear, ← Finset.sum_add_distrib, cutVec, Pi.mul_apply]
    exact Finset.sum_congr rfl fun ed _ => cube_local _ _ _ _ _ _
  rw [h, h1, h2, h3, zero_add, zero_add]

variable (X : StrandDescription G)

/-- Half the number of edges with `q (first e) (second e) = 1`, modulo `2`, is the sum over
unordered pairs of strands of the halved crossing number times `q`. -/
theorem half_card_eq [LinearOrder X.Strand] (q : X.Strand → X.Strand → ZMod 2)
    (hsymm : ∀ P P', q P P' = q P' P) (hdiag : ∀ P, q P P = 0) :
    (((univ.filter fun e => q (X.first e) (X.second e) = 1).card / 2 : ℕ) : ZMod 2) =
      ∑ p ∈ univ.filter (fun p : X.Strand × X.Strand => p.1 < p.2),
        halfCrossing X.first X.second p.1 p.2 * q p.1 p.2 := by
  have hev : Even (univ.filter fun e => q (X.first e) (X.second e) = 1).card := by
    rw [← ZMod.natCast_eq_zero_iff_even, card_filter_eq_one_cast]
    exact sum_branches_eq_zero X.first X.second X.crossing_even q hsymm hdiag
  apply zmod2_eq_of_iff
  rw [half_cast_eq_zero_iff hev]
  exact four_dvd_card_iff X.first X.second X.crossing_even q hsymm hdiag

/-- The weight `A'(P, P') = ½ cr(P, P') + cr_K(P, P')` of the graph of strands, `K` the edges
outside the cut of `x`. -/
noncomputable def familyWeight (x : V → ZMod 2) (P P' : X.Strand) : ZMod 2 :=
  halfCrossing X.first X.second P P' + crossWeight X.first X.second (fun e => 1 + cutVec G x e) P P'

omit [Fintype V] in
theorem familyWeight_symm (x : V → ZMod 2) (P P' : X.Strand) :
    familyWeight X x P P' = familyWeight X x P' P := by
  unfold familyWeight
  rw [halfCrossing_symm, crossWeight_symm]

/-- **The pairing through the strands**: for harmonic `r, s` with strand sets `Tr, Ts`,
`P_l(r, s) = ∑_{P < P'} A'(P, P') (Tr P + Tr P')(Ts P + Ts P')`. -/
theorem famPairing_eq_strands [LinearOrder X.Strand] {l : ZMod 2} {x : V → ZMod 2}
    (hx : IsLapSolution G l x) {r s : V → ZMod 2} (hr : IsHarmonic G r) (hs : IsHarmonic G s)
    (Tr Ts : X.Strand → ZMod 2) (hTr : ∀ e, cutVec G r e = Tr (X.first e) + Tr (X.second e))
    (hTs : ∀ e, cutVec G s e = Ts (X.first e) + Ts (X.second e)) :
    famPairing G l r s = ∑ p ∈ univ.filter (fun p : X.Strand × X.Strand => p.1 < p.2),
      familyWeight X x p.1 p.2 * ((Tr p.1 + Tr p.2) * (Ts p.1 + Ts p.2)) := by
  let q : X.Strand → X.Strand → ZMod 2 := fun P P' => (Tr P + Tr P') * (Ts P + Ts P')
  have hsymm : ∀ P P', q P P' = q P' P := fun P P' => by simp only [q]; ring
  have hdiag : ∀ P, q P P = 0 := fun P => by simp only [q, CharTwo.add_self_eq_zero, mul_zero]
  have hcut : cutPairing G r s = ∑ p ∈ univ.filter (fun p : X.Strand × X.Strand => p.1 < p.2),
      halfCrossing X.first X.second p.1 p.2 * q p.1 p.2 := by
    rw [← half_card_eq X q hsymm hdiag, cutPairing, cutCount_eq_card]
    congr 3
    refine Finset.filter_congr fun e _ => ?_
    rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hTr, hTs, q]
    exact StrandDescription.zmod2_and_iff _ _
  have hK : l * OrderEight.inner (degParity G) (r * s) =
      ∑ p ∈ univ.filter (fun p : X.Strand × X.Strand => p.1 < p.2),
        crossWeight X.first X.second (fun e => 1 + cutVec G x e) p.1 p.2 * q p.1 p.2 := by
    rw [← sum_weighted_lt X.first X.second _ q hsymm hdiag, ← sum_cutVec_three G hx hr hs]
    have h0 := sum_cutVec_mul_eq_zero G hs r
    have hq : ∀ e, q (X.first e) (X.second e) = cutVec G r e * cutVec G s e := fun e => by
      simp only [q, hTr, hTs]
    simp only [hq, add_mul, one_mul, Finset.sum_add_distrib, h0, zero_add]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [famPairing, hcut, hK, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [familyWeight, q]
  ring

/-- The strand set of a vector of the radical `S_l` is in the kernel of the Laplacian of the
weighted graph of strands. -/
theorem strandLaplacian_familyWeight [LinearOrder X.Strand] {l : ZMod 2} {x : V → ZMod 2}
    (hx : IsLapSolution G l x) {y : V → ZMod 2} (hy : y ∈ famRadical G l)
    (T : X.Strand → ZMod 2) (hT : ∀ e, cutVec G y e = T (X.first e) + T (X.second e))
    (P₀ : X.Strand) : strandLaplacian (familyWeight X x) T P₀ = 0 := by
  let ind : X.Strand → ZMod 2 := fun R => if R = P₀ then 1 else 0
  obtain ⟨r, hr, hrc⟩ := X.exists_harmonic ind
  have hp := hy.2 r hr
  rw [famPairing_eq_strands X hx hr hy.1 ind T hrc hT] at hp
  rw [← sum_lt_indicator _ (familyWeight_symm X x) T P₀]
  exact hp

/-- **The parity, for the family, from a strand description.** -/
theorem four_dvd_family (X : StrandDescription G) {l : ZMod 2} {x y₁ y₂ y₃ : V → ZMod 2} (hx : IsLapSolution G l x)
    (h₁ : y₁ ∈ famRadical G l) (h₂ : y₂ ∈ famRadical G l) (h₃ : y₃ ∈ famRadical G l) :
    4 ∣ cutCount G ![y₁, y₂, y₃] + 2 * cutCount G ![x, y₁, y₂, y₃] := by
  let _ : LinearOrder X.Strand :=
    LinearOrder.lift' (Fintype.equivFin X.Strand) (Fintype.equivFin X.Strand).injective
  obtain ⟨T₁, hT₁⟩ := (X.harmonic_iff y₁).mp h₁.1
  obtain ⟨T₂, hT₂⟩ := (X.harmonic_iff y₂).mp h₂.1
  obtain ⟨T₃, hT₃⟩ := (X.harmonic_iff y₃).mp h₃.1
  let q : X.Strand → X.Strand → ZMod 2 := fun P P' =>
    (T₁ P + T₁ P') * (T₂ P + T₂ P') * (T₃ P + T₃ P')
  have hsymm : ∀ P P', q P P' = q P' P := fun P P' => by simp only [q]; ring
  have hdiag : ∀ P, q P P = 0 := fun P => by simp only [q, CharTwo.add_self_eq_zero, mul_zero]
  have hq : ∀ e, q (X.first e) (X.second e) =
      cutVec G y₁ e * cutVec G y₂ e * cutVec G y₃ e := fun e => by simp only [q, hT₁, hT₂, hT₃]
  -- the three counts
  set s := univ.filter fun e => q (X.first e) (X.second e) = 1
  have ht₃ : cutCount G ![y₁, y₂, y₃] = s.card := by
    rw [cutCount_eq_card]
    congr 1
    refine Finset.filter_congr fun e _ => ?_
    rw [hq, ← StrandDescription.zmod2_and3_iff]
    simp [Fin.forall_fin_succ]
  have ht₄ : cutCount G ![x, y₁, y₂, y₃] = (s.filter fun e => cutVec G x e = 1).card := by
    rw [cutCount_eq_card, Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun e _ => ?_
    rw [hq, ← StrandDescription.zmod2_and3_iff]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Matrix.cons_val_zero,
      Matrix.cons_val_succ, and_true]
    tauto
  set kK := (s.filter fun e => ¬ cutVec G x e = 1).card
  have hsplit : s.card = (s.filter fun e => cutVec G x e = 1).card + kK :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hk : (kK : ZMod 2) = ∑ p ∈ univ.filter (fun p : X.Strand × X.Strand => p.1 < p.2),
      crossWeight X.first X.second (fun e => 1 + cutVec G x e) p.1 p.2 * q p.1 p.2 := by
    rw [← sum_weighted_lt X.first X.second _ q hsymm hdiag, ← card_filter_eq_one_cast]
    congr 2
    simp only [kK, s, Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun e _ => zmod2_and_not_iff _ _)
  have hev : Even s.card := by
    rw [← ZMod.natCast_eq_zero_iff_even, card_filter_eq_one_cast]
    exact sum_branches_eq_zero X.first X.second X.crossing_even q hsymm hdiag
  have hhalf := half_card_eq X q hsymm hdiag
  have hcubic := sum_lt_cubic_eq_zero (familyWeight X x) (familyWeight_symm X x) T₁ T₂ T₃
    (strandLaplacian_familyWeight X hx h₁ T₁ hT₁) (strandLaplacian_familyWeight X hx h₂ T₂ hT₂)
    (strandLaplacian_familyWeight X hx h₃ T₃ hT₃)
  have hsum : ((s.card / 2 + kK : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_add, hhalf, hk, ← Finset.sum_add_distrib, ← hcubic]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [familyWeight, q]
    ring
  rw [ZMod.natCast_eq_zero_iff_even] at hsum
  rw [ht₃, ht₄]
  obtain ⟨m, hm⟩ := hev
  obtain ⟨n, hn⟩ := hsum
  omega


/-- **Lemma 50.21 (the parity, for the family).** Let `G` be a plane multigraph, `l ∈ {0, 1}`,
`o` the vector of the parities of its degrees and `S_l` the radical of the form of Lemma 50.20;
let `y₀` (here `x`) satisfy `Lap y₀ = l o`, and let `y₁, y₂, y₃ ∈ S_l`. Then
`t₃ + 2 t₄ ≡ 0 (mod 4)`, where `t₃` is the number of the edges in the cuts of `y₁, y₂, y₃` and
`t₄` the number of those that lie in the cut of `y₀` as well. -/
theorem family_parity (hG : G.IsPlane) {l : ZMod 2} {x y₁ y₂ y₃ : V → ZMod 2}
    (hx : IsLapSolution G l x) (h₁ : y₁ ∈ famRadical G l) (h₂ : y₂ ∈ famRadical G l)
    (h₃ : y₃ ∈ famRadical G l) :
    4 ∣ cutCount G ![y₁, y₂, y₃] + 2 * cutCount G ![x, y₁, y₂, y₃] :=
  four_dvd_family (strandDescriptionOfPlane G hG) hx h₁ h₂ h₃

end Graph

end SymPlGH.Paper.OrderEightFamily
