module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Assembly

/-!
# The coordinate statement of (Section 15)

See Section 15:
`Structure.coordinateStatement : Structure.CoordinateStatement`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix
open GradedDensity (SpinIdx idxList)
open Structure

variable {S : SiteAlphabet} {G : ∀ t, GroupBasis S t} {M : ℕ} [NeZero M]
  (C : ∀ t, SiteCoords (G t).u (sitePar S t) (G t).deg M)

/-- The monomials of a word cover every pair (shift, character) of its coordinate group. -/
theorem monomials_surjective {w : List (Fin S.types)} (W : WordMonomials C w) (s : wordH C w)
    (χ : AddChar (wordH C w) ℂ) :
    ∃ g, (⟨W.shift g, W.shift_mem g⟩ : wordH C w) = s ∧ charOf (wordH C w) (W.L g) = χ := by
  classical
  let F : WordIdx G w → wordH C w × AddChar (wordH C w) ℂ :=
    fun g => (⟨W.shift g, W.shift_mem g⟩, charOf (wordH C w) (W.L g))
  have inj : Function.Injective F := by
    intro g h e
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at e
    apply W.determined g h e.1
    intro z hz
    exact DFunLike.congr_fun e.2 ⟨z, hz⟩
  have card : Fintype.card (WordIdx G w) = Fintype.card (wordH C w × AddChar (wordH C w) ℂ) := by
    rw [Fintype.card_prod, AddChar.card_eq, card_wordIdx, Fintype.card_congr (wordEquiv C w), sq]
  obtain ⟨g, hg⟩ := ((Fintype.bijective_iff_injective_and_card F).mpr ⟨inj, card⟩).2 (s, χ)
  exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩

end ShiftClock

namespace Structure

open Matrix
open GradedDensity (SpinIdx idxList)
open ShiftClock

/-- **(for Lemma 15.21), the coordinates** (Lemma 10.8). -/
theorem coordinateStatement : CoordinateStatement := by
  intro S G
  classical
  set L₀ := 2 * ∏ t, Fintype.card (G t).D with hL₀
  have L₀pos : 0 < L₀ := by
    apply Nat.mul_pos two_pos
    exact Finset.prod_pos fun t _ => Fintype.card_pos
  set M := 2 * L₀ with hMdef
  have : NeZero M := ⟨by omega⟩
  have hM : 2 ∣ M := dvd_mul_right 2 L₀
  have hhalf : M / 2 = L₀ := by omega
  have hD : ∀ t, Fintype.card (G t).D ∣ M / 2 := fun t => by
    rw [hhalf]
    exact (Finset.dvd_prod_of_mem (fun t => Fintype.card (G t).D) (Finset.mem_univ t)).trans
      (dvd_mul_left _ 2)
  have ne : ∀ t, Nonempty (Fin (S.spin t)) := fun t => by
    have h := Fintype.card_pos (α := (G t).D)
    rw [(G t).card] at h
    exact ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; simp at h⟩⟩
  have hc : ∀ t, Nonempty (SiteCoords (G t).u (sitePar S t) (G t).deg M) := fun t => by
    have := ne t
    exact exists_siteCoords (G t).basis (by rw [(G t).card, Fintype.card_fin]) hM (hD t)
  let C : ∀ t, SiteCoords (G t).u (sitePar S t) (G t).deg M := fun t => Classical.choice (hc t)
  refine ⟨M, hM, Nat.pos_of_ne_zero (NeZero.ne M), fun t => (C t).rank, coordN C,
    fun t => (C t).mat, fun t n => if h : n < S.spin t then (C t).par' ⟨n, h⟩ else 0,
    fun t => (C t).unitary, fun t a b => mem_algNum.mp ((C t).algebraic a b), ?_, ?_, ?_, ?_, ?_⟩
  · intro t a b h
    simp only [b.isLt, ↓reduceDIte]
    exact (C t).homogeneous a b h
  · intro t a b ha hb e
    simp only [coordN, ha, hb, ↓reduceDIte] at e
    exact congrArg Fin.val ((C t).inj e)
  · intro t
    refine ⟨(C t).H, fun v => ?_⟩
    rw [(C t).mem_h]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.val, k.isLt, by simp [coordN, k.isLt]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, by simp [coordN, ha]⟩
  · intro t
    refine ⟨(C t).signE, (C t).signC, fun a ha => ?_⟩
    simp only [coordN, ha, ↓reduceDIte]
    exact (C t).sign ⟨a, ha⟩
  · intro w v hv hmod
    obtain ⟨W⟩ := exists_wordMonomials C hM w
    set e := wordEquiv C w with he
    set B := wordB C w with hBdef
    set v' : SpinIdx S w → ℂ := Bᴴ *ᵥ v with hv'
    have hbc : basisChange (fun t => (C t).mat) w v = v' := basisChange_eq C w v
    have hB : Bᴴ * B = 1 := wordB_unitary C w
    have hB' : B * Bᴴ = 1 := mul_eq_one_comm.mp hB
    have vback : v = B *ᵥ v' := by rw [hv', mulVec_mulVec, hB', one_mulVec]
    set vH : wordH C w → ℂ := fun z => v' (e.symm z) with hvH
    have vH0 : vH ≠ 0 := by
      intro h0
      apply hv
      rw [vback]
      have : v' = 0 := funext fun a => by
        have := congrFun h0 (e a)
        simpa [vH] using this
      rw [this, mulVec_zero]
    have hmodH : ∀ s χ, ‖StabCoset.amp vH s χ‖ = 0 ∨
        ‖StabCoset.amp vH s χ‖ = ‖StabCoset.nrm vH‖ := by
      intro s χ
      obtain ⟨g, hs, hχ⟩ := monomials_surjective C W s χ
      have h := hmod g
      unfold ModulusZeroOrNorm at h
      have eq1 : star v ⬝ᵥ (wordProd w g *ᵥ v) = W.κ g * StabCoset.amp vH s χ := by
        rw [vback, dot_mulVec_left, mulVec_mulVec, mulVec_mulVec]
        change star v' ⬝ᵥ (wordMat C w g *ᵥ v') = _
        rw [dot_wmon C w (W.mon g) (W.shift_mem g) v', hs, hχ]
      have eq2 : star v ⬝ᵥ v = StabCoset.nrm vH := by
        rw [vback, dot_mulVec_left, mulVec_mulVec, hB, one_mulVec, nrm_eq C w v']
      have nκ : ‖W.κ g‖ = 1 := by
        have h1 : ‖star (W.κ g) * W.κ g‖ = 1 := by rw [W.κ_norm g, norm_one]
        rw [norm_mul, norm_star] at h1
        nlinarith [norm_nonneg (W.κ g)]
      change ‖star v ⬝ᵥ (wordProd w g *ᵥ v)‖ = 0 ∨ ‖star v ⬝ᵥ (wordProd w g *ᵥ v)‖ = _ at h
      rw [eq1, eq2, norm_mul, nκ, one_mul] at h
      exact h
    obtain ⟨o, J, q, ho, q0, supp, qpow, b, bsym, badd, bq⟩ :=
      StabCoset.exists_cosetQuadratic vH0 hmodH M hM
        (fun z => Subtype.ext (half_wordH C w z z.2))
    set J' := J.map (wordH C w).subtype with hJ'
    have inH : ∀ j ∈ J', j ∈ wordH C w := by
      rintro j ⟨j', -, rfl⟩; exact j'.2
    have pre : ∀ (j) (hj : j ∈ J'), (⟨j, inH j hj⟩ : wordH C w) ∈ J := by
      rintro j ⟨j', hj', rfl⟩; exact hj'
    let qG : (ℕ → ZMod M) → ℂ := fun z => if h : z ∈ wordH C w then q ⟨z, h⟩ else 1
    have qG_apply : ∀ z : wordH C w, qG z = q z := fun z => by simp [qG, z.2]
    refine ⟨vH o, o, J', qG, ho, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j
      rw [show qG j.val = q ⟨j.val, inH _ j.2⟩ from qG_apply ⟨j.val, inH _ j.2⟩]
      exact qpow _ (pre _ j.2)
    · show qG 0 = 1
      rw [show qG 0 = q 0 from qG_apply 0, q0]
    · refine ⟨fun j₁ j₂ => b ⟨j₁.val, inH _ j₁.2⟩ ⟨j₂.val, inH _ j₂.2⟩, fun j₁ j₂ =>
        bsym _ (pre _ j₁.2) _ (pre _ j₂.2), fun j₁ j₂ j₃ => ?_, fun j₁ j₂ => ?_⟩
      · have : (⟨(j₁ + j₂ : J').val, inH _ (j₁ + j₂).2⟩ : wordH C w) =
            ⟨j₁.val, inH _ j₁.2⟩ + ⟨j₂.val, inH _ j₂.2⟩ := rfl
        simp only [this, badd]
      · have : (⟨(j₁ + j₂ : J').val, inH _ (j₁ + j₂).2⟩ : wordH C w) =
            ⟨j₁.val, inH _ j₁.2⟩ + ⟨j₂.val, inH _ j₂.2⟩ := rfl
        show qG (j₁ + j₂ : J').val = qG j₁.val * qG j₂.val * _
        rw [show qG (j₁ + j₂ : J').val = q ⟨(j₁ + j₂ : J').val, inH _ (j₁ + j₂).2⟩ from
            qG_apply ⟨_, inH _ (j₁ + j₂).2⟩,
          show qG j₁.val = q ⟨j₁.val, inH _ j₁.2⟩ from qG_apply ⟨_, inH _ j₁.2⟩,
          show qG j₂.val = q ⟨j₂.val, inH _ j₂.2⟩ from qG_apply ⟨_, inH _ j₂.2⟩, this]
        exact bq _ (pre _ j₁.2) _ (pre _ j₂.2)
    · intro x
      have hx : concatCoords (fun t => (C t).rank) (coordN C) w (idxList x) = (e x : ℕ → ZMod M) :=
        rfl
      have vx : basisChange (fun t => (C t).mat) w v x = vH (e x) := by
        rw [hbc]; simp [vH]
      rw [vx, supp (e x), hx]
      by_cases hmem : e x - o ∈ J
      · rw [if_true_of hmem, if_true_of ⟨((e x - o : wordH C w) : ℕ → ZMod M),
          AddSubgroup.mem_map_of_mem _ hmem, by simp⟩]
        congr 1
        rw [show ((e x : ℕ → ZMod M) - (o : ℕ → ZMod M)) = ((e x - o : wordH C w) : ℕ → ZMod M)
          from rfl, qG_apply]
      · rw [if_false_of hmem, if_false_of]
        rintro ⟨j, ⟨j', hj', rfl⟩, hj⟩
        apply hmem
        have : e x - o = j' := by
          apply Subtype.ext
          simp only [AddSubgroup.coe_sub, AddSubgroup.subtype_apply] at hj ⊢
          rw [← hj]; abel
        rw [this]; exact hj'

end Structure

end SymPlGH.Evaluation.Odd.Overlap
