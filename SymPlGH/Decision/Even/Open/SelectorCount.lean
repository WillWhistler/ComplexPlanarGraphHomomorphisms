module

public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves

/-!
# The Euler count of the open selector

Lemma 14.5 (Euler elimination gives a move; Theorem 42.1): over the vertices
and faces of a connected component, `Σ_v (4 - deg v) + Σ_f (4 - |f|) = 8`, and every term is at most
two since degrees and face lengths are even and positive. Two vertices and one face contribute at most
six, so some other vertex has degree two or some other face has length two
(`exists_twoDartCycle_off`).

The count is `four_mul_orbitCount_le_of_twoDart_mem`: when every two-dart cycle of an alternating
permutation meets a given set of darts, the orbit count is at most a quarter of the number of darts
plus half the size of that set.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **The orbit bound of an alternating permutation**: the cycles of a permutation reversing a colour have
even length at least two; if every cycle of length two meets `roots`, every other cycle has length at least
four, so `4 · orbitCount p ≤ |D| + 2 |roots|`. -/
theorem four_mul_orbitCount_le_of_twoDart_mem (p : Perm D) (roots : Finset D) (colour : D → Bool)
    (flips : ∀ d, colour (p d) = !(colour d))
    (atRoot : ∀ d, TwoDartCycle p d → ∃ r ∈ roots, p.SameCycle d r) :
    4 * orbitCount p ≤ Fintype.card D + 2 * roots.card := by
  classical
  let cycles := p.cycleFactorsFinset
  let chosen := roots.image (fun r => p.cycleOf r)
  have moved := not_fixed_of_colour_flip colour flips
  have chosenSub : chosen ⊆ cycles := by
    intro c hc
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hc
    exact cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr (moved r))
  have chosenCard : chosen.card ≤ roots.card := Finset.card_image_le
  have lowerChosen (c : Perm D) (hc : c ∈ chosen) : 2 ≤ c.supportFinset.card :=
    (mem_cycleFactorsFinset_iff.mp (chosenSub hc)).1.two_le_card_supportFinset
  have lower (c : Perm D) (hc : c ∈ cycles \ chosen) : 4 ≤ c.supportFinset.card := by
    have listed := (Finset.mem_sdiff.mp hc).1
    have cycle := (mem_cycleFactorsFinset_iff.mp listed).1
    obtain ⟨d, hd⟩ := cycle.nonempty_supportFinset
    have read : c = p.cycleOf d := (eq_cycleOf_of_mem_cycleFactorsFinset_iff p c listed d).mpr hd
    have positive := cycle.two_le_card_supportFinset
    have even : c.supportFinset.card % 2 = 0 := Nat.even_iff.mp
      (read ▸ even_card_cycleSupport_of_colour_flip p colour flips d)
    by_contra short
    have two : c.supportFinset.card = 2 := by omega
    have centre := (twoDartCycle_iff_card_cycleSupport (moved d)).mpr (read ▸ two)
    obtain ⟨r, hr, same⟩ := atRoot d centre
    exact (Finset.mem_sdiff.mp hc).2
      (Finset.mem_image.mpr ⟨r, hr, (read.trans same.cycleOf_eq).symm⟩)
  have total : (∑ c ∈ cycles, c.supportFinset.card) = Fintype.card D := by
    have full : p.supportFinset = Finset.univ := by
      ext d
      simp [moved d]
    rw [← Finset.card_univ, ← full, ← sum_cycleType]
    rfl
  have split : (∑ c ∈ cycles \ chosen, c.supportFinset.card) + (∑ c ∈ chosen, c.supportFinset.card) =
      ∑ c ∈ cycles, c.supportFinset.card := Finset.sum_sdiff chosenSub
  have sizes : (cycles \ chosen).card + chosen.card = cycles.card :=
    Finset.card_sdiff_add_card_eq_card chosenSub
  have count : cycles.card = orbitCount p := by
    rw [orbitCount_eq_card_cycleFactorsFinset_add]
    have noFixed : Fintype.card {d // p d = d} = 0 := by
      rw [Fintype.card_subtype]
      simp [moved]
    rw [noFixed, add_zero]
  have sumLower : (cycles \ chosen).card * 4 ≤ ∑ c ∈ cycles \ chosen, c.supportFinset.card := by
    simpa [smul_eq_mul] using Finset.card_nsmul_le_sum (cycles \ chosen) (fun c => c.supportFinset.card) 4 lower
  have sumChosen : chosen.card * 2 ≤ ∑ c ∈ chosen, c.supportFinset.card := by
    simpa [smul_eq_mul] using Finset.card_nsmul_le_sum chosen (fun c => c.supportFinset.card) 2 lowerChosen
  omega

/-- **The count of the open selector** (Lemma 14.5): on a connected plane checkerboard map, with at most two
excluded vertex cycles (given by darts `vertexRoots`) and at most one excluded face cycle (`faceRoots`), some
vertex of degree two lies on no excluded vertex cycle, or some face of length two on no excluded face cycle. -/
theorem exists_twoDartCycle_off (S : PermutationSystem D) (C : S.CheckerboardColouring)
    (connected : S.componentCount = 1) (plane : S.planarEulerMeasure = 0)
    (vertexRoots faceRoots : Finset D) (vertexCard : vertexRoots.card ≤ 2) (faceCard : faceRoots.card ≤ 1) :
    (∃ d, TwoDartCycle S.left d ∧ ∀ r ∈ vertexRoots, ¬ S.left.SameCycle d r) ∨
      (∃ d, TwoDartCycle (S.left * S.right) d ∧ ∀ r ∈ faceRoots, ¬ (S.left * S.right).SameCycle d r) := by
  by_contra missing
  have noVertex : ∀ d, TwoDartCycle S.left d → ∃ r ∈ vertexRoots, S.left.SameCycle d r := by
    intro d two
    by_contra none
    exact missing (Or.inl ⟨d, two, fun r hr same => none ⟨r, hr, same⟩⟩)
  have noFace : ∀ d, TwoDartCycle (S.left * S.right) d →
      ∃ r ∈ faceRoots, (S.left * S.right).SameCycle d r := by
    intro d two
    by_contra none
    exact missing (Or.inr ⟨d, two, fun r hr same => none ⟨r, hr, same⟩⟩)
  have vertex_bound := four_mul_orbitCount_le_of_twoDart_mem S.left vertexRoots C.faceColour
    C.colour_at_next_vertex noVertex
  have faceBound := four_mul_orbitCount_le_of_twoDart_mem (S.left * S.right) faceRoots C.shore
    C.shore_at_next_face noFace
  let _ : LinearOrder D := LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  obtain ⟨half, hcard⟩ := FinitePairing.even_card_of_involutive_fixedPointFree S.right C.pairInvolutive
    C.pair_fixed_point_free
  unfold planarEulerMeasure eulerPotential at plane
  rw [connected] at plane
  omega

end SymPlGH.Decision.Even.Open
