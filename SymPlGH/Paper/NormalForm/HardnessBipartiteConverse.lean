module

public import SymPlGH.Paper.NormalForm.HardnessBipartiteLift
public import SymPlGH.Paper.NormalForm.HardnessConverse
public import SymPlGH.Paper.NormalForm.HardnessBipartite

@[expose] public section

attribute [local simp] Function.swap

/-!
# A bipartite normal form passes the reduction

The sorted counterpart of `HardnessConverse`. For a zero-free rectangular matrix
of algebraic numbers on two nonempty shores with a bipartite normal form `F`,
a purification of the complex image passes the class tests on both shores
(`BipartiteNormalForm.m1Pass_of_purification`), the lift at an admissible power
has a reduced presentation, and its zero sheet is a twinned block expansion of
the Hadamard factor of `F` whose power sums on each shore are proportional to
those of the Hadamard part of `F` (`bipartiteRunWitnessOfNormalForm`). Hence
a run of the reduction passes exactly at a block with a bipartite normal form
(`run_passes_iff_hasBipartiteNormalForm`).

The power sums of one shore are treated once (`side_moments`): both the sheet
and the Hadamard part give `ε_a(d)` times a sum over the magnitudes, by the
profile law of that side, and both sums are nonzero at a degree where some
class does not vanish.
-/

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators

/-! ### The power sums of one shore -/

section SideMoments

variable {e m tw : ℕ} (PC : (Fin e → Fin 2) → Fin m → Fin tw → ℂ) (MC : Fin tw → ℂ)
  (Lm : Fin m → ℕ → ℂ) (Tg : Fin m → ℕ → ℂ) (Φ : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
  (cB : ℂ → ℂ) (cF : ℂ → ℂ) (VB VF : Finset ℂ)
  (hL : ∀ a d, Lm a d = ∑ v ∈ VB, cB v * Φ d (phaseProfile PC MC 0 a d) v)
  (hT : ∀ a d, Tg a d = ∑ v ∈ VF, cF v * phaseProfile PC MC 0 a d v)
  (hΦ : ∀ d (P : ℂ → ℂ) (ε : ℂ), Φ d (ε • P) = ε • Φ d P)
  (hΦ0 : ∀ d, Φ d 0 = 0)
  (hLne : ∀ a d, phaseProfile PC MC 0 a d ≠ 0 → Lm a d ≠ 0)
  (hTne : ∀ a d, phaseProfile PC MC 0 a d ≠ 0 → Tg a d ≠ 0)
  (law : ProfileLaw PC MC)

include hL hT hΦ hΦ0 hLne hTne law in
/-- **Proportional power sums on one shore**: two families of sums of the
profiles of a side against two weightings, both nonzero at a degree where some
class does not vanish, are proportional degree by degree, with one nonzero
constant for all indices. -/
theorem side_moments (d : ℕ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a, Lm a d = κ * Tg a d := by
  classical
  by_cases hall : ∀ a, phaseProfile PC MC 0 a d = 0
  · refine ⟨1, one_ne_zero, fun a => ?_⟩
    rw [hL, hT, hall a, hΦ0]
    simp
  simp only [not_forall] at hall
  obtain ⟨a₀, ha₀⟩ := hall
  obtain ⟨π, hπ⟩ := law d
  set X := ∑ v ∈ VB, cB v * Φ d π v
  set Y := ∑ v ∈ VF, cF v * π v
  have hX : ∀ a ε, phaseProfile PC MC 0 a d = ε • π → Lm a d = ε * X := by
    intro a ε h
    rw [hL, h, hΦ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  have hY : ∀ a ε, phaseProfile PC MC 0 a d = ε • π → Tg a d = ε * Y := by
    intro a ε h
    rw [hT, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨ε₀, -, h₀⟩ := hπ a₀
  have hXne : X ≠ 0 := by
    intro h0
    apply hLne a₀ d ha₀
    rw [hX a₀ ε₀ h₀, h0, mul_zero]
  have hYne : Y ≠ 0 := by
    intro h0
    apply hTne a₀ d ha₀
    rw [hY a₀ ε₀ h₀, h0, mul_zero]
  refine ⟨X / Y, div_ne_zero hXne hYne, fun a => ?_⟩
  obtain ⟨ε, -, h⟩ := hπ a
  rw [hX a ε h, hY a ε h]
  field_simp

end SideMoments


/-! ### Generic facts on one shore -/

theorem exists_magnitude_of_profile_ne_zero' {e m tw : ℕ} {P : (Fin e → Fin 2) → Fin m → Fin tw → ℂ}
    {M : Fin tw → ℂ} {s : Fin e → Fin 2} {a : Fin m} {d : ℕ} (h : phaseProfile P M s a d ≠ 0) :
    ∃ k, phaseProfile P M s a d (M k) ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ := Function.ne_iff.mp h
  by_contra hno
  simp only [not_exists, not_not] at hno
  apply hw
  unfold phaseProfile
  refine Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => ?_
  exfalso
  apply hw
  rw [← hk]
  exact hno k

section SideActive

variable {l r m' n' : ℕ} {B : Fin l → Fin r → ℂ} {E : Fin m' → Fin l} {E' : Fin n' → Fin r}
  {t : Fin l → ℝ} {w' : Fin r → ℂ} (G : GridPresentation (copyTable B E E' (fun x => (t x : ℂ)) w'))
  {e m tw : ℕ} (colour : Fin l ≃ (Fin e → Fin 2) × Fin m × Fin tw)
  (P : (Fin e → Fin 2) → Fin m → Fin tw → ℂ) (M : Fin tw → ℂ)
  (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (onto : Function.Surjective E)
  (onto' : Function.Surjective E') (ht : ∀ x, 0 < t x) (hw' : ∀ y, w' y ≠ 0)
  (hlab : ∀ i i', (G.leftCore i = G.leftCore i' ∧ G.leftWord i = G.leftWord i') ↔
    ((colour (E i)).1 = (colour (E i')).1 ∧ (colour (E i)).2.1 = (colour (E i')).2.1))
  (hphase : ∀ i, G.leftPhase i = P (colour (E i)).1 (colour (E i)).2.1 (colour (E i)).2.2)
  (hlev : ∀ x x', rowLevel B x = rowLevel B x' ↔ M (colour x).2.2 = M (colour x').2.2)

include hlab hphase hlev onto onto' ht hw' hr live in
/-- At a colour whose class has a profile not vanishing at the magnitude of the
colour, the residue is active. -/
theorem rowActive_of_profile (o : Fin l) (d : ℕ)
    (h : phaseProfile P M (colour o).1 (colour o).2.1 d (M (colour o).2.2) ≠ 0) :
    RowActive B o d := by
  classical
  intro h0
  have hm := rowProfile_mul_of G colour P M hr live onto onto' ht hw' hlab hphase hlev o d
    (rowLevel B o)
  rw [h0, Pi.zero_apply, zero_mul] at hm
  have hz : ∃ z, rowLevel B z = rowLevel B o := ⟨o, rfl⟩
  rw [dite_eq_left hz] at hm
  have e : M (colour hz.choose).2.2 = M (colour o).2.2 := (hlev _ _).mp hz.choose_spec
  rw [e] at hm
  exact h hm.symm

end SideActive

/-! ### A purification of a rectangular block -/

/-- A zero-free rectangular matrix of algebraic numbers has a purification of
its complex image (Lemma 18.4). -/
theorem exists_purificationB {l r : ℕ} (A : Fin l → Fin r → Qbar) (hA : ∀ x y, A x y ≠ 0) :
    ∃ B : Fin l → Fin r → ℂ, IsPurification (fun x y => qbarι (A x y)) B := by
  let M : SymmetricInteraction Qbar (l + r) :=
    ⟨fun i j => SymPlGH.Paper.blockTable (Matrix.of A) (finSumFinEquiv.symm i)
      (finSumFinEquiv.symm j),
      fun _ _ => SymPlGH.Paper.blockTable_symmetric _ _ _⟩
  obtain ⟨P, hP⟩ := presentationCoverage (l + r) M
  let Bk : Fin l → Fin r → P.field.K := fun x y => P.interaction.table (Fin.castAdd r x)
    (Fin.natAdd l y)
  have hBk : ∀ x y, P.field.intoQbar (Bk x y) = A x y := by
    intro x y
    have := congrArg (fun N : SymmetricInteraction Qbar (l + r) => N.table (Fin.castAdd r x)
      (Fin.natAdd l y)) hP
    change P.field.intoQbar (P.interaction.table _ _) = _ at this
    rw [this]
    simp [M, SymPlGH.Paper.blockTable]
  have zf : ∀ i j, Bk i j ≠ 0 := fun i j h => hA i j (by rw [← hBk, h, map_zero])
  obtain ⟨B', -, -, -, hpur⟩ := exists_sortedPurification P.field Bk zf
  have he : (EdgeProblem.sorted P.field Bk).entry = fun x y => qbarι (A x y) := by
    funext x y
    exact congrArg qbarι (hBk x y)
  rw [he] at hpur
  exact ⟨_, hpur⟩



/-! ### Generic weights on one side -/

section SideWeights

variable {e m tw : ℕ}

open Classical in
/-- Multiplicities depending on the magnitude, read at the complex magnitudes. -/
def multAtGen (MF : Fin tw → Qbar) (n : Fin tw → ℕ) (v : ℂ) : ℂ :=
  if h : ∃ k, qbarι (MF k) = v then (n h.choose : ℂ) else 0

theorem multAtGen_eq (MF : Fin tw → Qbar) (n : Fin tw → ℕ) (hn : ∀ k k', MF k = MF k' → n k = n k')
    (k : Fin tw) : multAtGen MF n (qbarι (MF k)) = n k := by
  classical
  have h : ∃ k', qbarι (MF k') = qbarι (MF k) := ⟨k, rfl⟩
  unfold multAtGen
  rw [dite_eq_left h, hn _ _ (qbarι.injective h.choose_spec)]

/-- The power sums of the Hadamard part on one side, through the profiles. -/
theorem target_eq_gen (PF : (Fin e → Fin 2) → Fin m → Fin tw → Qbar) (MF : Fin tw → Qbar)
    (n : Fin tw → ℕ) (hn : ∀ k k', MF k = MF k' → n k = n k') (a : Fin m) (d : ℕ) :
    qbarι (∑ k, (n k : Qbar) * PF 0 a k ^ d) =
      ∑ v ∈ Finset.univ.image (fun k => qbarι (MF k)), multAtGen MF n v *
        phaseProfile (fun s a k => qbarι (PF s a k)) (fun k => qbarι (MF k)) 0 a d v := by
  rw [map_sum, ← sum_weight_eq_profile]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_natCast, map_pow, multAtGen_eq MF n hn]

theorem target_ne_zero_gen (PF : (Fin e → Fin 2) → Fin m → Fin tw → Qbar) (MF : Fin tw → Qbar)
    (n : Fin tw → ℕ) (hn : AdmissibleMultiplicities PF MF n) (a : Fin m) (d : ℕ)
    (hact : phaseProfile (fun s a k => qbarι (PF s a k)) (fun k => qbarι (MF k)) 0 a d ≠ 0) :
    qbarι (∑ k, (n k : Qbar) * PF 0 a k ^ d) ≠ 0 := by
  refine (map_ne_zero _).mpr (hn.2.2 a d fun h0 => hact ?_)
  rw [phaseProfile_map_eq qbarι qbarι.injective, h0]
  classical
  funext v
  unfold onImage
  split_ifs <;> simp

end SideWeights

/-! ### The run of a bipartite normal form -/

section ConverseB

variable {l r : ℕ} {A : Fin l → Fin r → Qbar} (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
  (F : BipartiteNormalForm A)

include hA in
theorem imageB_ne_zero : ∀ x y, qbarι (A x y) ≠ 0 := fun x y => (map_ne_zero _).mpr (hA x y)

/-- A purification of the complex image. -/
def convBB : Fin l → Fin r → ℂ := (exists_purificationB A hA).choose

theorem convBB_purification : IsPurification (fun x y => qbarι (A x y)) (convBB hA) :=
  (exists_purificationB A hA).choose_spec

/-- The map back from the purification. -/
def convTB : BackTransport (convBB hA) (fun x y => qbarι (A x y)) :=
  (convBB_purification hA).backTransport (imageB_ne_zero hA)

/-- The bipartite normal form of the complex image. -/
def convFCB : BipartiteNormalForm (fun x y => qbarι (A x y)) := F.map qbarι qbarι.injective

/-- The bipartite normal form of the purification, with positive magnitudes. -/
def convFBB : BipartiteNormalForm (convBB hA) := (convFCB F).positiveForm (T := convTB hA)

theorem convFBB_posR : ∀ k, ∃ q : ℚ, 0 < q ∧ (convFBB hA F).rowMagnitude k = q :=
  fun _ => ⟨_, (convTB hA).positive _, rfl⟩

theorem convFBB_posC : ∀ k, ∃ q : ℚ, 0 < q ∧ (convFBB hA F).colMagnitude k = q :=
  fun _ => ⟨_, (convTB hA).positive _, rfl⟩

/-- An admissible power for the purification. -/
def convKB : ℕ :=
  (exists_liftPower (convBB hA) hl hr (convBB_purification hA).1
    (convBB_purification hA).2.1).choose

theorem convKB_power : LiftPower (convBB hA) (convKB hl hr hA) :=
  (exists_liftPower (convBB hA) hl hr (convBB_purification hA).1
    (convBB_purification hA).2.1).choose_spec

/-- The lift of the purification. -/
def convLB : LiftData (convBB hA) :=
  liftOfB hl hr (convBB_purification hA).2.1 (convKB hl hr hA) (convKB_power hl hr hA)

/-- The presentation of the lift. -/
def convGB : GridPresentation (convLB hl hr hA).table :=
  (convFBB hA F).liftPresentationB (convFBB_posR hA F) (convFBB_posC hA F) hl hr
    (convBB_purification hA).2.1 (convKB hl hr hA) (convKB_power hl hr hA)

/-- The run of a bipartite normal form. -/
def convRunB : Run fun x y => qbarι (A x y) :=
  ⟨convBB hA, convBB_purification hA, convLB hl hr hA⟩

include F in
theorem convRunB_pass : M1Pass (convRunB hl hr hA).B :=
  (convFBB hA F).m1Pass (convFBB_posR hA F) (convFBB_posC hA F) hl hr (convBB_purification hA).2.1
    (convKB hl hr hA) (convKB_power hl hr hA) (convBB_purification hA).1

theorem convGB_reduced : (convGB hl hr hA F).Reduced :=
  (convFBB hA F).liftPresentationB_reduced (convFBB_posR hA F) (convFBB_posC hA F) hl hr
    (convBB_purification hA).2.1 (convKB hl hr hA) (convKB_power hl hr hA)

/-- The zero sheet of the presentation of the lift, as a twinned block expansion
of the Hadamard factor of `F`. -/
def convExpansionB :
    TwinnedBlockExpansion (F.hadamard.map qbarι)
      ((convGB hl hr hA F).sheet (fun _ => false) fun _ => false) where
  rowIndex i := (convGB hl hr hA F).leftCore i.1
  colIndex j := (convGB hl hr hA F).rightCore j.1
  rowIndex_surjective a := by
    obtain ⟨i, hc, hw⟩ := (convGB hl hr hA F).left_onto a fun _ => false
    exact ⟨⟨i, hw⟩, hc⟩
  colIndex_surjective b := by
    obtain ⟨j, hc, hw⟩ := (convGB hl hr hA F).right_onto b fun _ => false
    exact ⟨⟨j, hw⟩, hc⟩
  scale := (convGB hl hr hA F).scale
  scale_ne_zero := (convGB hl hr hA F).scale_ne_zero
  rowPhase i := (convGB hl hr hA F).leftPhase i.1
  colPhase j := (convGB hl hr hA F).rightPhase j.1
  rowPhase_finOrder i := (convGB hl hr hA F).leftPhase_torsion i.1
  colPhase_finOrder j := (convGB hl hr hA F).rightPhase_torsion j.1
  entry i j := by
    change (convLB hl hr hA).table i.1 j.1 = _
    rw [(convGB hl hr hA F).entry]
    have hi : (convGB hl hr hA F).leftWord i.1 = fun _ => false := i.2
    have hj : (convGB hl hr hA F).rightWord j.1 = fun _ => false := j.2
    rw [hi, hj, wordFactor_self, mul_one]
    rfl

end ConverseB


section ConverseMoments

variable {l r : ℕ} {A : Fin l → Fin r → Qbar} (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
  (F : BipartiteNormalForm A)

theorem rowPowerSum_eq_labelMoment (a : Fin F.order) (d : ℕ) :
    (convExpansionB hl hr hA F).rowPowerSum a d =
      labelMoment (convGB hl hr hA F).leftCore (convGB hl hr hA F).leftWord
        (convGB hl hr hA F).leftPhase a (fun _ => false) d := by
  classical
  set G := convGB hl hr hA F
  unfold TwinnedBlockExpansion.rowPowerSum labelMoment
  rw [Finset.sum_filter]
  have key := sum_subtype_ite (fun i => G.leftWord i = fun _ => false)
    (fun i => G.leftCore i = a) (fun i => G.leftPhase i ^ d)
  refine Eq.trans ?_ (key.trans ?_)
  · convert rfl <;> rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : G.leftCore i = a <;> by_cases h2 : G.leftWord i = fun _ => false
  · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩]
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 h.2)]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1)]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1)]

theorem colPowerSum_eq_labelMoment (b : Fin F.order) (d : ℕ) :
    (convExpansionB hl hr hA F).colPowerSum b d =
      labelMoment (convGB hl hr hA F).rightCore (convGB hl hr hA F).rightWord
        (convGB hl hr hA F).rightPhase b (fun _ => false) d := by
  classical
  set G := convGB hl hr hA F
  unfold TwinnedBlockExpansion.colPowerSum labelMoment
  rw [Finset.sum_filter]
  have key := sum_subtype_ite (fun j => G.rightWord j = fun _ => false)
    (fun j => G.rightCore j = b) (fun j => G.rightPhase j ^ d)
  refine Eq.trans ?_ (key.trans ?_)
  · convert rfl <;> rfl
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : G.rightCore j = b <;> by_cases h2 : G.rightWord j = fun _ => false
  · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩]
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 h.2)]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1)]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1)]

/-- **The row power sums of the zero sheet are proportional to those of the
Hadamard part of `F`.** -/
theorem conv_row_moments {n : Fin F.rowTwins → ℕ} (hn : F.RowAdmissible n) (d : ℕ) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a, (convExpansionB hl hr hA F).rowPowerSum a d =
      κ * qbarι (∑ k, (n k : Qbar) * F.rowPhase 0 a k ^ d) := by
  classical
  set FC := convFCB F
  set FB := convFBB hA F
  set T := convTB hA
  set sp := (convBB_purification hA).2.1
  set k := convKB hl hr hA
  set L := convLB hl hr hA
  set G := convGB hl hr hA F
  have hlev := FB.rowLevel_iff (convFBB_posR hA F)
  have ht' : ∀ y, (L.t' y : ℂ) ≠ 0 := fun y => by exact_mod_cast (L.t'_pos y).ne'
  have hlab : ∀ i i', (G.leftCore i = G.leftCore i' ∧ G.leftWord i = G.leftWord i') ↔
      ((FB.rowColour (L.E i)).1 = (FB.rowColour (L.E i')).1 ∧
        (FB.rowColour (L.E i)).2.1 = (FB.rowColour (L.E i')).2.1) := fun i i' => by
    change ((FB.rowColour (L.E i)).2.1 = (FB.rowColour (L.E i')).2.1 ∧
      (fun j => decide ((FB.rowColour (L.E i)).1 j = 1)) =
        fun j => decide ((FB.rowColour (L.E i')).1 j = 1)) ↔ _
    rw [BipartiteNormalForm.decide_word_iff]
    exact And.comm
  have hL : ∀ a d, (convExpansionB hl hr hA F).rowPowerSum a d =
      ∑ v ∈ Finset.univ.image FB.rowMagnitude,
        copiesAtGen hr sp FB.rowColour FB.rowMagnitude k v *
          sideProfile (T := T) FC.rowMagnitude FC.firstRowTwin FC.inJ_rowMagnitude d
            (phaseProfile FC.rowPhase FC.rowMagnitude 0 a d) v := by
    intro a d
    rw [rowPowerSum_eq_labelMoment,
      show labelMoment G.leftCore G.leftWord G.leftPhase a (fun _ => false) d = _ from
        labelMoment_shore_eq hr sp FB.rowColour FB.rowMagnitude hlev L.E k
          (card_rows_liftOfB hl hr sp k (convKB_power hl hr hA)) FB.rowPhase a (fun _ => false) d]
    have hz : (fun j : Fin FB.bits => boolBit ((fun _ => false) j)) = (0 : Fin FB.bits → Fin 2) :=
      funext fun _ => rfl
    rw [hz]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show phaseProfile FB.rowPhase FB.rowMagnitude 0 a d = _ from
      phaseProfile_side FC.rowMagnitude FC.firstRowTwin FC.inJ_rowMagnitude FC.rowMagnitude_reduced
        FC.rowPhase 0 a d]
  refine side_moments FC.rowPhase FC.rowMagnitude _ _ _ _ _ _ _ hL
    (fun a d => target_eq_gen F.rowPhase F.rowMagnitude n hn.2.1 a d)
    (fun d P ε => sideProfile_smul _ _ _ d P ε) (fun d => ?_) (fun a d hact => ?_)
    (fun a d hact => target_ne_zero_gen F.rowPhase F.rowMagnitude n hn a d hact) FC.rowProfileLaw d
  · funext v
    unfold sideProfile
    split_ifs <;> simp
  · -- a class that does not vanish gives a nonzero moment
    obtain ⟨k₁, hk₁⟩ := exists_magnitude_of_profile_ne_zero' hact
    set o := FB.rowColour.symm (0, a, k₁)
    have ho : FB.rowColour o = (0, a, k₁) := Equiv.apply_symm_apply _ _
    have hB : phaseProfile FB.rowPhase FB.rowMagnitude 0 a d (FB.rowMagnitude k₁) ≠ 0 := by
      rw [show phaseProfile FB.rowPhase FB.rowMagnitude 0 a d = _ from
        phaseProfile_side FC.rowMagnitude FC.firstRowTwin FC.inJ_rowMagnitude
          FC.rowMagnitude_reduced
          FC.rowPhase 0 a d]
      unfold sideProfile
      have h : ∃ k', sideMagnitude (T := T) FC.rowMagnitude FC.firstRowTwin FC.inJ_rowMagnitude k' =
          FB.rowMagnitude k₁ := ⟨k₁, rfl⟩
      rw [dite_eq_left h]
      have e : FC.rowMagnitude h.choose = FC.rowMagnitude k₁ :=
        (sideMagnitude_eq_iff _ _ _ FC.rowMagnitude_reduced _ _).mp h.choose_spec
      rw [e]
      exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_finOrder (sideRoot_torsion _ _ _ _))) hk₁
    have hact' : RowActive (convBB hA) o d := by
      refine rowActive_of_profile G FB.rowColour FB.rowPhase FB.rowMagnitude hr
        (convBB_purification hA).1 L.onto L.onto' L.t_pos ht' hlab (fun _ => rfl) hlev o d ?_
      rw [ho]
      exact hB
    have hval := (convKB_power hl hr hA).2.1 o d hact'
    have mom := labelMoment_eq_profileValue (convBB hA) L.E L.E' (fun x => (L.t x : ℂ))
      (fun y => (L.t' y : ℂ)) G hr (Fin.pos (Function.surjInv L.onto' ⟨0, hr⟩))
      (convBB_purification hA).1 L.onto L.onto' L.t L.t_pos (fun _ => rfl) L.k L.c L.mult d o
    have hc : G.leftCore (Function.surjInv L.onto o) = a := by
      change (FB.rowColour (L.E (Function.surjInv L.onto o))).2.1 = a
      rw [Function.surjInv_eq L.onto o, ho]
    have hw : G.leftWord (Function.surjInv L.onto o) = fun _ => false := by
      funext j
      change decide ((FB.rowColour (L.E (Function.surjInv L.onto o))).1 j = 1) = false
      rw [Function.surjInv_eq L.onto o, ho]
      rfl
    rw [hc, hw] at mom
    have e := (rowPowerSum_eq_labelMoment hl hr hA F a d).trans mom
    exact fun h0 => (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (ne_zero_of_finOrder (G.leftPhase_torsion _)))
      (pow_ne_zero _ (by exact_mod_cast L.c_pos.ne'))) hval) (e.symm.trans h0)

theorem conv_col_moments {n : Fin F.colTwins → ℕ} (hn : F.ColAdmissible n) (d : ℕ) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a, (convExpansionB hl hr hA F).colPowerSum a d =
      κ * qbarι (∑ k, (n k : Qbar) * F.colPhase 0 a k ^ d) := by
  classical
  set FC := convFCB F
  set FB := convFBB hA F
  set T := convTB hA
  set sp := (convBB_purification hA).2.1
  set spT := specialized_transpose sp
  set k := convKB hl hr hA
  set L := convLB hl hr hA
  set G := convGB hl hr hA F
  set Gt := transposedLiftPresentation G
  have hlev := FB.colLevel_iff (convFBB_posC hA F)
  have ht : ∀ x, (L.t x : ℂ) ≠ 0 := fun x => by exact_mod_cast (L.t_pos x).ne'
  have liveT : ∀ y x, transposeTable (convBB hA) y x ≠ 0 := fun y x =>
    (convBB_purification hA).1 x y
  have hlab : ∀ j j', (Gt.leftCore j = Gt.leftCore j' ∧ Gt.leftWord j = Gt.leftWord j') ↔
      ((FB.colColour (L.E' j)).1 = (FB.colColour (L.E' j')).1 ∧
        (FB.colColour (L.E' j)).2.1 = (FB.colColour (L.E' j')).2.1) := fun j j' => by
    change ((FB.colColour (L.E' j)).2.1 = (FB.colColour (L.E' j')).2.1 ∧
      (fun u => decide ((FB.colColour (L.E' j)).1 u = 1)) =
        fun u => decide ((FB.colColour (L.E' j')).1 u = 1)) ↔ _
    rw [BipartiteNormalForm.decide_word_iff]
    exact And.comm
  have hL : ∀ a d, (convExpansionB hl hr hA F).colPowerSum a d =
      ∑ v ∈ Finset.univ.image FB.colMagnitude,
        copiesAtGen hl spT FB.colColour FB.colMagnitude k v *
          sideProfile (T := T) FC.colMagnitude FC.firstColTwin FC.inJ_colMagnitude d
            (phaseProfile FC.colPhase FC.colMagnitude 0 a d) v := by
    intro a d
    rw [colPowerSum_eq_labelMoment,
      show labelMoment G.rightCore G.rightWord G.rightPhase a (fun _ => false) d = _ from
        labelMoment_shore_eq hl spT FB.colColour FB.colMagnitude hlev L.E' k
          (card_cols_liftOfB hl hr sp k (convKB_power hl hr hA)) FB.colPhase a (fun _ => false) d]
    have hz : (fun j : Fin FB.bits => boolBit ((fun _ => false) j)) = (0 : Fin FB.bits → Fin 2) :=
      funext fun _ => rfl
    rw [hz]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show phaseProfile FB.colPhase FB.colMagnitude 0 a d = _ from
      phaseProfile_side FC.colMagnitude FC.firstColTwin FC.inJ_colMagnitude FC.colMagnitude_reduced
        FC.colPhase 0 a d]
  refine side_moments FC.colPhase FC.colMagnitude _ _ _ _ _ _ _ hL
    (fun a d => target_eq_gen F.colPhase F.colMagnitude n hn.2.1 a d)
    (fun d P ε => sideProfile_smul _ _ _ d P ε) (fun d => ?_) (fun a d hact => ?_)
    (fun a d hact => target_ne_zero_gen F.colPhase F.colMagnitude n hn a d hact) FC.colProfileLaw d
  · funext v
    unfold sideProfile
    split_ifs <;> simp
  · obtain ⟨k₁, hk₁⟩ := exists_magnitude_of_profile_ne_zero' hact
    set o := FB.colColour.symm (0, a, k₁)
    have ho : FB.colColour o = (0, a, k₁) := Equiv.apply_symm_apply _ _
    have hB : phaseProfile FB.colPhase FB.colMagnitude 0 a d (FB.colMagnitude k₁) ≠ 0 := by
      rw [show phaseProfile FB.colPhase FB.colMagnitude 0 a d = _ from
        phaseProfile_side FC.colMagnitude FC.firstColTwin FC.inJ_colMagnitude
          FC.colMagnitude_reduced
          FC.colPhase 0 a d]
      unfold sideProfile
      have h : ∃ k', sideMagnitude (T := T) FC.colMagnitude FC.firstColTwin FC.inJ_colMagnitude k' =
          FB.colMagnitude k₁ := ⟨k₁, rfl⟩
      rw [dite_eq_left h]
      have e : FC.colMagnitude h.choose = FC.colMagnitude k₁ :=
        (sideMagnitude_eq_iff _ _ _ FC.colMagnitude_reduced _ _).mp h.choose_spec
      rw [e]
      exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_finOrder (sideRoot_torsion _ _ _ _))) hk₁
    have hact' : RowActive (transposeTable (convBB hA)) o d := by
      refine rowActive_of_profile Gt FB.colColour FB.colPhase FB.colMagnitude hl
        liveT L.onto' L.onto
        L.t'_pos ht hlab (fun _ => rfl) hlev o d ?_
      rw [ho]
      exact hB
    have hval := (convKB_power hl hr hA).2.2 o d hact'
    have mom := labelMoment_eq_profileValue (transposeTable (convBB hA)) L.E' L.E
      (fun y => (L.t' y : ℂ)) (fun x => (L.t x : ℂ)) Gt hl
        (Fin.pos (Function.surjInv L.onto ⟨0, hl⟩))
      liveT L.onto' L.onto L.t' L.t'_pos (fun _ => rfl) L.k L.c' L.mult' d o
    have hc : Gt.leftCore (Function.surjInv L.onto' o) = a := by
      change (FB.colColour (L.E' (Function.surjInv L.onto' o))).2.1 = a
      rw [Function.surjInv_eq L.onto' o, ho]
    have hw : Gt.leftWord (Function.surjInv L.onto' o) = fun _ => false := by
      funext j
      change decide ((FB.colColour (L.E' (Function.surjInv L.onto' o))).1 j = 1) = false
      rw [Function.surjInv_eq L.onto' o, ho]
      rfl
    rw [hc, hw] at mom
    have e : (convExpansionB hl hr hA F).colPowerSum a d =
        labelMoment Gt.leftCore Gt.leftWord Gt.leftPhase a (fun _ => false) d :=
      colPowerSum_eq_labelMoment hl hr hA F a d
    exact fun h0 => (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (ne_zero_of_finOrder (Gt.leftPhase_torsion _)))
      (pow_ne_zero _ (by exact_mod_cast L.c'_pos.ne'))) hval) ((e.trans mom).symm.trans h0)

end ConverseMoments


section ConverseWitness

variable {l r : ℕ} {A : Fin l → Fin r → Qbar} (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
  (F : BipartiteNormalForm A)

/-- **A bipartite normal form has a run witness**: for a zero-free rectangular
matrix of algebraic numbers on two nonempty shores, every bipartite normal form
comes from a passing run of the structural reduction on the complex image, with
a reduced presentation whose zero sheet is a twinned block expansion of the
Hadamard factor with power sums on each shore proportional to those of the
Hadamard part. -/
def bipartiteRunWitnessOfNormalForm : F.RunWitness qbarι where
  run := convRunB hl hr hA
  pass := convRunB_pass hl hr hA F
  presentation := convGB hl hr hA F
  reduced := convGB_reduced hl hr hA F
  rowWord := fun _ => false
  colWord := fun _ => false
  rowMult := (exists_admissibleMultiplicities F.rowPhase F.rowMagnitude F.rowPhase_root).choose
  colMult := (exists_admissibleMultiplicities F.colPhase F.colMagnitude F.colPhase_root).choose
  rowAdmissible := (exists_admissibleMultiplicities F.rowPhase F.rowMagnitude
    F.rowPhase_root).choose_spec
  colAdmissible := (exists_admissibleMultiplicities F.colPhase F.colMagnitude
    F.colPhase_root).choose_spec
  expansion := convExpansionB hl hr hA F
  rowMoments := conv_row_moments hl hr hA F
    (exists_admissibleMultiplicities F.rowPhase F.rowMagnitude F.rowPhase_root).choose_spec
  colMoments := conv_col_moments hl hr hA F
    (exists_admissibleMultiplicities F.colPhase F.colMagnitude F.colPhase_root).choose_spec

end ConverseWitness

/-- **Every bipartite normal form of a block has a run witness.** -/
theorem nonempty_bipartiteRunWitness {l r : ℕ} {A : Fin l → Fin r → Qbar} (hl : 0 < l) (hr : 0 < r)
    (hA : ∀ x y, A x y ≠ 0) (F : BipartiteNormalForm A) : Nonempty (F.RunWitness qbarι) :=
  ⟨bipartiteRunWitnessOfNormalForm hl hr hA F⟩

/-- **The structural tests pass exactly at a block with a bipartite normal form**
(Sections 20 and 40, sorted mode): for a zero-free rectangular matrix of
algebraic numbers on two nonempty shores and any run of the structural reduction
on its complex image, the run passes — its purification passes the class tests
on both shores and its lift has a reduced presentation — if and only if the
matrix has a bipartite normal form. -/
theorem run_passes_iff_hasBipartiteNormalForm {l r : ℕ} {A : Fin l → Fin r → Qbar} (hl : 0 < l)
    (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0) (R : Run fun x y => qbarι (A x y)) :
    R.Passes ↔ HasBipartiteNormalForm A := by
  constructor
  · rintro ⟨pass, G, red⟩
    exact ⟨sortedRunForm (imageB_ne_zero hA) R pass.2 hl hr G red⟩
  · rintro ⟨F⟩
    have h : (convRunB hl hr hA).Passes := ⟨convRunB_pass hl hr hA F, convGB hl hr hA F,
      convGB_reduced hl hr hA F⟩
    exact (Run.passes_iff hl hr _ R).mp h

namespace BipartiteNormalForm

variable {K : Type} [Field K] {l r : ℕ} {A : Fin l → Fin r → K}

theorem rows_pos (F : BipartiteNormalForm A) : 0 < l :=
  Fin.pos (F.rowColour.symm (0, ⟨0, F.order_pos⟩, ⟨0, F.rowTwins_pos⟩))

theorem cols_pos (F : BipartiteNormalForm A) : 0 < r :=
  Fin.pos (F.colColour.symm (0, ⟨0, F.order_pos⟩, ⟨0, F.colTwins_pos⟩))

end BipartiteNormalForm

/-- **A bipartite normal form passes the class tests at every purification**
(Theorem 20.2, both shores), under any embedding of the algebraic numbers. -/
theorem BipartiteNormalForm.m1Pass_of_purification {l r : ℕ} {A : Fin l → Fin r → Qbar}
    (F : BipartiteNormalForm A) (ι : Qbar →+* ℂ) {B : Fin l → Fin r → ℂ}
    (h : IsPurification (fun x y => ι (A x y)) B) : M1Pass B := by
  have hA' : ∀ x y, ι (A x y) ≠ 0 := fun x y => (map_ne_zero _).mpr (F.entry_ne_zero x y)
  have hl := F.rows_pos
  have hr := F.cols_pos
  let T := h.backTransport hA'
  let FB := (F.map ι ι.injective).positiveForm (T := T)
  have hposR : ∀ k, ∃ q : ℚ, 0 < q ∧ FB.rowMagnitude k = q := fun k => ⟨_, T.positive _, rfl⟩
  have hposC : ∀ k, ∃ q : ℚ, 0 < q ∧ FB.colMagnitude k = q := fun k => ⟨_, T.positive _, rfl⟩
  obtain ⟨k, power⟩ := exists_liftPower B hl hr h.1 h.2.1
  exact FB.m1Pass hposR hposC hl hr h.2.1 k power h.1

end SymPlGH.Paper
