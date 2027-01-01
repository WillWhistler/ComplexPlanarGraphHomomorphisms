module

public import SymPlGH.Paper.Walk.Omega

/-!
# The walk on the plane map: one face

The walk lemma: one face. At the end of the walk the last
inserted equality (`ThreadWalk.finalTie s.T b₋ d`) joins the last row `r_k`
of the thread, after its last dart `b₋`, to the current row, after the
entering dart `d`; the map stays plane. One face of the result carries
`x₁` (the corner of the dotted dart `ϖ₂₁` of the first inserted equality),
`r₀` (the corner of its dart `b₁`), `r_k` (the corner of the new dotted dart
`ϖ_h`) and `x₂` (the corner of `d₂`), in the order `x₁, r₀, r_k, x₂` if the
walk ends at `d₂`, and `x₁, r₀, x₂, r_k` if it ends at `d₀`, whether or not
column vertices were passed before the first step (`walk_one_face`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Source SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf xOf nd StageHyp)
open SymPlGH.Hardness.Sorted.ThreadWalk (pairs zOf weight expandAll ins newRow newO tauP tauPath finalTie)
open SymPlGH.Hardness.Sorted.ThreadFace (phi Cyc4)
open SymPlGH.Hardness.Sorted.ThreadParts (newK newSg newVc newRowIdx edgeOf)

variable {D₀ : Type} [DecidableEq D₀]

/-- The invariant of the walk together with the invariant of `Ω`. -/
def InvD (s : State D₀) : Prop :=
  ∃ (base r0i rEnd nx : ℕ) (vc rowIdx : s.D → ℕ) (VL : List (s.D × Thread.Part Unit ℕ)) (R : List s.D)
    (Hist : ℕ → List (Thread.Part Unit ℕ)) (fs ts : ℕ → Thread.Edge) (aD : List s.D),
    RunInv s base r0i rEnd nx vc rowIdx VL R Hist fs ts aD ∧ OPart s R ∧ s.d0 ≠ s.d2

theorem InvD.move {s : State D₀} (I : InvD s) : InvD s.move := by
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, O, h02⟩ := I
  by_cases hE : s.Ended
  · rw [move_ended hE]; exact ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, O, h02⟩
  · obtain ⟨w, R, rfl⟩ : ∃ w R0, R = w :: R0 := by
      cases hR : R with
      | nil => exact absurd (I.ended_iff.mpr hR) hE
      | cons w R0 => exact ⟨w, R0, rfl⟩
    by_cases hp : s.IsPass
    · have hm : s.move = s.pass := by simp [State.move, hE, hp]
      rw [hm]
      exact ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, (I.pass_spec hp).1, O.pass I hp, h02⟩
    · have hm : s.move = s.step := by simp [State.move, hE, hp]
      obtain ⟨R', VL', I', -, hE'⟩ := I.step_spec hp
      rw [hm]
      exact ⟨_, _, _, _, _, _, VL', R', _, _, _, _, I', O.step I hp hE' I',
        fun e => h02 (Sum.inl_injective e)⟩

variable (G : Gadget)

theorem walk_invD (n : ℕ) : InvD (walk G n) := by
  induction n with
  | zero =>
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, start_runInv G, start_oPart G, ?_⟩
    intro e
    have e' : G.d0 = G.d2 := e
    exact G.hx (e' ▸ Equiv.Perm.SameCycle.refl _ _)
  | succ n ih => rw [walk_succ]; exact ih.move

/-- **One face.** At the end of the walk, the last inserted equality
keeps the map plane, and one face of the closed map carries `x₁, r₀, r_k, x₂`
in this order if the walk ends at `d₂`, and `x₁, r₀, x₂, r_k` if it ends at
`d₀`. -/
theorem walk_one_face {n : ℕ} {s : State G.D} (hs : walk G n = s) (hE : s.Ended) :
    ∃ b0 b1 w21, s.bm = some b0 ∧ s.r0 = some b1 ∧ s.w21 = some w21 ∧
      (finalTie s.T b0 s.d).planarEulerMeasure = 0 ∧
      (finalTie s.T b0 s.d).left.SameCycle (.inl w21) (.inl s.d0) ∧
      (finalTie s.T b0 s.d).left.SameCycle (.inr (0, true)) (.inl b0) ∧
      (finalTie s.T b0 s.d).left.SameCycle (.inl (s.T.left s.d2)) (.inl s.d2) ∧
      (s.d = s.d2 → s.T.left s.d = s.T.left s.d2 ∧
        Cyc4 (phi (finalTie s.T b0 s.d)) ![.inl w21, .inl b1, .inr (0, true), .inl (s.T.left s.d)]) ∧
      (s.d = s.d0 →
        Cyc4 (phi (finalTie s.T b0 s.d)) ![.inl w21, .inl b1, .inl (s.T.left s.d2), .inr (0, true)]) := by
  subst hs
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, O, hd02⟩ := walk_invD G n
  generalize walk G n = s at *
  have hR := I.ended_iff.mp hE
  subst hR
  obtain ⟨h1, h2⟩ := hE
  obtain ⟨tail, b0, b1, w21, cEnd, Sh, hb, hr0, hw21, hwx, Ie, Om, ht1, ht2, ht3, ht4, ht5⟩ := O.post h1
  have Ie0 := I.W.inv
  rw [hb] at Ie0
  have hbd : b0 ≠ s.d := fun e => (Ie0.last b0 rfl).1 (e ▸ by simp)
  have hv := I.W.parts.hvc
  have hvM := ThreadClose.finalTie_sameCycle_iff hv hbd
  have hL : (s.d :: ([] : List s.D)).getLast (List.cons_ne_nil _ _) = s.d := rfl
  refine ⟨b0, b1, w21, hb, hr0, hw21, ThreadWalk.finalTie_plane Ie0,
    (hvM _ _).mpr ((hv _ _).mp hwx), (hvM _ _).mpr rfl,
    (hvM _ _).mpr ((hv _ _).mp (ThreadMap.sameCycle_of_apply rfl).symm), ?_, ?_⟩
  · intro hd2
    obtain ⟨hc, ht⟩ := ht4 (hL.trans hd2)
    subst ht
    have Ie' : ThreadWalk.Inv s.T s.row s.o (some b0) s.d [] := by rw [← hb]; exact Ie
    exact ⟨by rw [hd2], ThreadFace.omega_end_linked Ie' Om hc⟩
  · intro hd0
    have hc := ht5 (hL.trans hd0)
    have Ie' : ThreadWalk.Inv s.T s.row s.o (some b0) s.d tail := by rw [← hb]; exact Ie
    replace Om : ThreadFace.OmegaInv s.T s.row s.d b0 b1 w21 (s.T.left s.d2) cEnd tail Sh := Om
    obtain ⟨dd1, dd2, dd3⟩ := Om.dist
    -- the corners of the passes
    have hpa := pass_arc Ie'.inv tail s.d Ie'.chain (fun u hu => (ht3 u (by rwa [hL])).1)
    have hk : (phi s.T ^ (2 * tail.length)) (s.T.left s.d) = w21 := by
      rw [hpa.1, Om.lastC]; exact hc
    have hb1F : (phi s.T).SameCycle (s.T.left s.d) b1 :=
      ⟨(2 * tail.length + 1 : ℕ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hk, Om.yc]⟩
    have hb1d : b1 ≠ s.T.left s.d := by
      cases tail with
      | nil =>
        intro e; apply dd3
        rw [e]; simpa using hk.symm
      | cons a t => exact fun e => (Om.notCorner s.d (by simp)).2.1 e.symm
    have hb1S : b1 ∉ Sh := fun h => hb1d (Om.away hb1F b1 (by simp) h)
    have hs2S : s.T.left s.d2 ∉ Sh := fun h => by
      have e := Om.away hb1F _ (by simp) h
      exact hd02 (hd0.symm.trans (s.T.left.injective e).symm)
    have hwd : s.T.right w21 ≠ s.d := by
      intro e; apply hb1d; rw [← Om.yc]; simp only [phi, Equiv.Perm.mul_apply]; rw [e]
    refine cyc4_separated_arc Ie'.inv hbd Om.shChain Om.shHead Om.shLast Om.shPrev Om.yc Om.na.1 Om.onΩ
      hb1F hb1S hs2S hwd dd1 dd2 hk ?_
    intro j hj e
    obtain ⟨u, hu, hu'⟩ := hpa.2 j hj
    have hu2 : u ≠ s.d2 := by
      have hum := List.mem_of_mem_dropLast hu
      rcases List.mem_cons.mp hum with rfl | hum
      · rw [hd0]; exact hd02
      · exact fun e2 => I.d2Past (e2 ▸ (ht1 u hum).1)
    rcases hu' with hu' | hu'
    · exact hu2 (s.T.left.injective (hu'.symm.trans e))
    · have hcol := (ht3 u (by rwa [hL])).2
      rw [← hu', e, I.W.inv.hrow, I.rows.2] at hcol
      exact Bool.noConfusion hcol

end SymPlGH.Paper.Walk
