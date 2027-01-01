module

public import SymPlGH.Hardness.Sorted.PumpOneOps
public import SymPlGH.Paper.RealHadamard.PaleyMatrix

/-!
# The untwinned cube at order twelve fails finite raw type

Take the Paley matrix `H` of order twelve itself, with no twin bits, as a sorted edge. Write
`T_ixy = ∑_r H_ir H_xr H_yr` for the value of a column star with three row leaves. The cube
`K_{4,4}` minus a perfect matching has two cofacial row vertices as marks, with labels `i, j`.
With `x, y` the labels of the other two row vertices, its two-mark table is

  `P_ij = ∑_{x,y} T_ixy T_jxy T_ijx T_ijy`.

The cube is built from stars by the ordered plane operations of the library: cut rotation, copy
gathering of a final interval of marks, juxtaposition, and the interval join, which sums the
shared marks. So `P` is a sorted two-mark tensor at two row-shore marks, for every edge `B`.

For the Paley matrix, `P_00 = 12⁴ = 20736` and `P_ij = 6144` at distinct finite `i, j`
(here at `i = 1`, `j = 2`). The ratio `27/8` of these two nonzero entries has infinite
multiplicative order, so the parallel powers of `P` at the two marks lie on infinitely many
rays: the untwinned edge fails finite raw type in sorted mode. The cube has odd inner degrees,
and this witness disappears for the twinned double.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.FiniteType SymPlGH.Hardness.Sorted.PumpOne
open scoped BigOperators

section Tables

variable {L R S : Type} [Fintype R] [CommSemiring S]

/-- The value `T_abc = ∑_r B_ar B_br B_cr` of a column star with three row leaves. -/
def starValue (B : Matrix L R S) (a b c : L) : S := ∑ r, B a r * B b r * B c r

theorem starValue_swap12 (B : Matrix L R S) (a b c : L) : starValue B a b c = starValue B b a c :=
  Finset.sum_congr rfl fun r _ => by ring

theorem starValue_swap23 (B : Matrix L R S) (a b c : L) : starValue B a b c = starValue B a c b :=
  Finset.sum_congr rfl fun r _ => by ring

/-- **The cube table** `P_ij = ∑_{x,y} T_ixy T_jxy T_ijx T_ijy` of `K_{4,4}` minus a perfect
matching, at two row vertices as marks. -/
def cubeTable [Fintype L] (B : Matrix L R S) (i j : L) : S :=
  ∑ x, ∑ y, starValue B i x y * starValue B j x y * starValue B i j x * starValue B i j y

theorem cubeTable_map [Fintype L] {S' : Type} [CommSemiring S'] (B : Matrix L R S) (φ : S →+* S')
    (i j : L) :
    cubeTable (B.map φ) i j = φ (cubeTable B i j) := by
  simp [cubeTable, starValue, map_sum, map_mul]

end Tables

section Realization

variable {L R K : Type} [Fintype L] [Fintype R] [Field K] (B : Matrix L R K)

/-- A function of row colours at `n` ordered marks is realized by a sorted tensor whose marks
all lie on the row shore. -/
def RowRealizes (n : ℕ) (F : (Fin n → L) → K) : Prop :=
  ∃ f ∈ rowTensors B n, ∀ x, f (Sum.inl ∘ x) = F x

variable {B}

theorem RowRealizes.congr {n : ℕ} {F G : (Fin n → L) → K} (h : RowRealizes B n F)
    (e : ∀ x, G x = F x) : RowRealizes B n G := by
  obtain ⟨f, hf, hv⟩ := h
  exact ⟨f, hf, fun x => (hv x).trans (e x).symm⟩

theorem RowRealizes.rotate {a : ℕ} {F : (Fin (a + 2) → L) → K} (h : RowRealizes B (a + 2) F) :
    RowRealizes B (a + 2) (fun x => F (x ∘ finRotate (a + 2))) := by
  obtain ⟨f, hf, hv⟩ := h
  exact ⟨_, rowTensors_rotate B hf, fun x => hv (x ∘ finRotate (a + 2))⟩

theorem copyGatherPins_comp {C D : Type} (g : C → D) {a b : ℕ} (x : Fin (a + 1) → C) :
    copyGatherPins (b := b) (g ∘ x) = g ∘ copyGatherPins (b := b) x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [copyGatherPins]

theorem RowRealizes.gather {a b : ℕ} {F : (Fin (a + (b + 1)) → L) → K}
    (h : RowRealizes B (a + (b + 1)) F) :
    RowRealizes B (a + 1) (fun x => F (copyGatherPins (b := b) x)) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, rowTensors_gather B hf, fun x => ?_⟩
  show f (copyGatherPins (Sum.inl ∘ x)) = _
  rw [copyGatherPins_comp]
  exact hv _

theorem RowRealizes.juxtapose_rev {a c : ℕ} {F : (Fin a → L) → K} {G : (Fin c → L) → K}
    (hF : RowRealizes B a F) (hG : RowRealizes B c G) :
    RowRealizes B (a + c) (fun x =>
      F (fun i => x (Fin.castAdd c i)) * G (fun j => x (Fin.natAdd a j.rev))) := by
  obtain ⟨f, hf, hv⟩ := hF
  obtain ⟨g, hg, hw⟩ := hG
  exact ⟨_, rowTensors_juxtaposeRev B hf hg, fun x => congrArg₂ (· * ·) (hv _) (hw _)⟩

theorem sum_fin_one_fun {X M : Type*} [Fintype X] [AddCommMonoid M] (φ : (Fin 1 → X) → M) :
    ∑ z, φ z = ∑ s, φ (fun _ => s) :=
  (Fintype.sum_bijective (fun s : X => fun _ : Fin 1 => s)
    ⟨fun s t h => congrFun h 0, fun z => ⟨z 0, funext fun j => by rw [Fin.fin_one_eq_zero j]⟩⟩
    _ _ fun _ => rfl).symm

theorem append_comp {C D : Type} (g : C → D) {a b : ℕ} (u : Fin a → C) (v : Fin b → C) :
    Fin.append (fun i => g (u i)) (fun j => g (v j)) = g ∘ Fin.append u v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The interval join along one shared row mark, which becomes a summed row vertex. -/
theorem RowRealizes.seam {a c : ℕ} {F : (Fin (a + 1) → L) → K} {G : (Fin (c + 1) → L) → K}
    (hF : RowRealizes B (a + 1) F) (hG : RowRealizes B (c + 1) G) :
    RowRealizes B (a + c) (fun x => ∑ z : L,
      F (Fin.append (fun i => x (Fin.castAdd c i)) (fun _ : Fin 1 => z)) *
        G (Fin.append (fun j => x (Fin.natAdd a j.rev)) (fun _ : Fin 1 => z))) := by
  obtain ⟨f, hf, hv⟩ := hF
  obtain ⟨g, hg, hw⟩ := hG
  refine ⟨_, rowTensors_joinSeam B (a := a) (b := 1) (c := c) hf hg, fun x => ?_⟩
  simp only [boundarySeamContraction, Function.comp_apply]
  rw [sum_fin_one_fun, Fintype.sum_sum_type, add_eq_left.mpr (Finset.sum_eq_zero fun r _ => ?_)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [← hv, ← hw]
    congr 2 <;> exact append_comp Sum.inl _ _
  · rw [eq_zero_of_wrong B hf _ (Fin.natAdd a 0) (by simp [shoreOf]), zero_mul]

/-- **A column star with three row leaves** is realized at three row marks. -/
theorem rowRealizes_star : RowRealizes B 3 (fun x => starValue B (x 0) (x 1) (x 2)) := by
  have h1 := mem_juxtaposeRev B (mem_edgePow B 1) (mem_edgePow B 1)
  have w1 : (Fin.append ![(0 : Fin 2), 1] (fun j => (![(0 : Fin 2), 1] : Fin 2 → Fin 2) j.rev) :
      Fin (2 + 2) → Fin 2) = (![0, 0, 1, 1] : Fin (2 + 2) → Fin 2) ∘ finRotate (2 + 2) := by
    decide
  rw [w1] at h1
  have h2 := mem_rotate B (a := 2) h1
  have w2 : (![0, 0, 1, 1] : Fin (2 + 2) → Fin 2) =
      (![0, 0, 1] : Fin (2 + 1) → Fin 2) ∘ gatherMap 2 1 := by
    decide
  rw [w2] at h2
  have h3 := mem_gather B (a := 2) (b := 1) h2
  have h4 := mem_joinSeam B (a := 2) (b := 1) (c := 1) (u := ![0, 0, 1]) (v := ![0, 1])
    (by decide) h3 (mem_edgePow B 1)
  have w4 : boundarySeamWord (a := 2) (b := 1) (c := 1) (![0, 0, 1] : Fin (2 + 1) → Fin 2)
      (![0, 1] : Fin (1 + 1) → Fin 2) = fun _ => 0 := by
    decide
  rw [w4] at h4
  refine ⟨_, h4, fun x => ?_⟩
  simp only [boundarySeamContraction, Function.comp_apply]
  rw [sum_fin_one_fun, Fintype.sum_sum_type, add_eq_right.mpr (Finset.sum_eq_zero fun s _ => ?_)]
  · simp only [starValue]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc _ = edgePow B 1 ![Sum.inl (x 1), Sum.inr r] * edgePow B 1 ![Sum.inl (x 0), Sum.inr r] *
          edgePow B 1 ![Sum.inl (x 2), Sum.inr r] := by
          congr 1
      _ = _ := by simp only [edgePow_apply, pow_one]; ring
  · rw [eq_zero_of_wrong B (mem_edgePow B 1) _ 1
      (by show shoreOf (Sum.inl s : L ⊕ R) ≠ 1; simp [shoreOf])]
    simp

/-- Two stars glued at two of their leaves: the boundary is `j, y, i, x` in cyclic order. -/
theorem rowRealizes_twoStars : RowRealizes B 4 (fun g =>
    starValue B (g 3) (g 0) (g 1) * starValue B (g 3) (g 2) (g 1)) := by
  have h := ((((rowRealizes_star (B := B)).juxtapose_rev (rowRealizes_star (B := B))).rotate
    (a := 4)).rotate (a := 4)).gather (a := 4) (b := 1)
  have h' := ((h.rotate (a := 3)).rotate (a := 3)).gather (a := 3) (b := 1)
  exact h'.congr fun g => rfl

/-- The second stage: a star at `i, x, j`, with `x` summed. -/
theorem rowRealizes_threeStars : RowRealizes B 3 (fun k => ∑ z : L,
    starValue B z (k 2) (k 0) * starValue B z (k 1) (k 0) * starValue B (k 2) (k 1) z) := by
  have h := (((rowRealizes_twoStars (B := B)).seam (a := 3) (c := 2)
    (rowRealizes_star (B := B))).rotate (a := 3)).gather (a := 3) (b := 1)
  have h' := ((h.rotate (a := 2)).rotate (a := 2)).gather (a := 2) (b := 1)
  exact h'.congr fun k => rfl

/-- The cube before the last identifications: a star at `i, j, y`, with `y` summed. -/
theorem rowRealizes_cubeRaw : RowRealizes B 2 (fun t => ∑ w : L, (∑ z : L,
    starValue B z (t 0) w * starValue B z (t 1) w * starValue B (t 0) (t 1) z) *
      starValue B (t 1) (t 0) w) := by
  have h0 := ((rowRealizes_threeStars (B := B)).rotate (a := 1)).rotate (a := 1)
  have h := ((h0.seam (a := 2) (c := 2) (rowRealizes_star (B := B))).rotate (a := 2)).gather
    (a := 2) (b := 1)
  have h' := (h.rotate (a := 1)).gather (a := 1) (b := 1)
  exact h'.congr fun t => rfl

/-- **The cube table is a sorted two-mark tensor** at two row-shore marks, for every edge. -/
theorem rowRealizes_cubeTable : RowRealizes B 2 (fun t => cubeTable B (t 0) (t 1)) := by
  refine (rowRealizes_cubeRaw (B := B)).congr fun t => ?_
  simp only [cubeTable, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  rw [starValue_swap12 B w (t 0) z, starValue_swap12 B w (t 1) z,
    starValue_swap12 B (t 1) (t 0) z]

end Realization

section Paley

/-- The Paley matrix of order twelve over `ℚ`. -/
def paleyRat : Matrix (Fin 12) (Fin 12) ℚ := paley.map (Int.cast : ℤ → ℚ)

theorem cubeTable_paley_zero : cubeTable paley 0 0 = 20736 := by decide

theorem cubeTable_paley_one_two : cubeTable paley 1 2 = 6144 := by decide

theorem cubeTable_paleyRat (i j : Fin 12) :
    cubeTable paleyRat i j = ((cubeTable paley i j : ℤ) : ℚ) :=
  cubeTable_map paley (Int.castRingHom ℚ) i j

theorem not_isOfFinOrder_ratio : ¬ IsOfFinOrder ((20736 : ℚ) / 6144) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have : (1 : ℚ) < (20736 / 6144) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  rw [h] at this
  exact lt_irrefl _ this

/-- **The untwinned cube fails finite raw type.** The Paley matrix of order twelve, as a
sorted edge with no twin bits, does not have finite raw type: the parallel powers of the cube
table at its two cofacial row marks lie on infinitely many rays, since the entries
`P_00 = 20736` and `P_12 = 6144` have ratio `27/8` of infinite order. -/
theorem paley_not_sortedFRT : ¬ SortedFRT paleyRat := by
  intro hfrt
  obtain ⟨f, hf, hv⟩ := rowRealizes_cubeTable (B := paleyRat)
  have hfin := (sortedFRT_iff_distinct paleyRat).1 hfrt 2 (fun _ => 0)
  have hpow : (projectiveRay ℚ '' Set.range (fun j : ℕ => fun x => f x ^ (j + 1))).Finite := by
    refine hfin.subset (Set.image_mono ?_)
    rintro _ ⟨j, rfl⟩
    exact rowTensors_pow paleyRat hf j
  have ht := hasTorsionRatios_of_finite_powerRays f hpow
  have v00 : f (Sum.inl ∘ ![0, 0]) = 20736 := by
    rw [hv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [cubeTable_paleyRat, cubeTable_paley_zero]
    norm_num
  have v12 : f (Sum.inl ∘ ![1, 2]) = 6144 := by
    rw [hv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [cubeTable_paleyRat, cubeTable_paley_one_two]
    norm_num
  have := ht (Sum.inl ∘ ![0, 0]) (Sum.inl ∘ ![1, 2]) (by rw [v00]; norm_num) (by rw [v12]; norm_num)
  rw [v00, v12] at this
  exact not_isOfFinOrder_ratio this

/-- The same, for the physical matrix of the untwinned Paley edge in sorted mode. -/
theorem paley_not_frt : ¬ FRT (PhysicalMatrix.sorted 12 12 paleyRat) :=
  paley_not_sortedFRT

end Paley

end SymPlGH.Paper.RealHadamard
