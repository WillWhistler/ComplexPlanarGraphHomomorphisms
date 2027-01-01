module

public import SymPlGH.Paper.TwistedQuad
public import SymPlGH.Paper.TypesGluing
public import SymPlGH.Paper.Statement.Gadget

/-!
# The family `Q_g` has finite type

For `g(0) = 0`, the value of `Q_g` on a plane multigraph is `2^(r|V|)` times the number of
labellings with harmonic coordinates. These labellings form the kernel of the Laplacian, so
their number is a power of two. The pairing of two gadget values with matching boundaries is the
value of the closed plane graph obtained by gluing one gadget to the mirror image of the other, so
every entry of a Gram matrix of gadget values is a power of two. By the closed-value criterion,
the gadget values at every boundary lie on finitely many lines: `Q_g` has finite type, over `ℚ`
and over `ℂ`.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight SymPlGH.Paper
open TwistedQuad

section Kernel

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The Laplacian of labellings `k : V → 𝔽₂^r`, as an additive map. -/
def TwistedQuad.laplacianHom {r : ℕ} (G : MultiGraph V E) :
    (V → Fin r → ZMod 2) →+ (V → Fin r → ZMod 2) where
  toFun k := laplacianVec G k
  map_zero' := by
    funext v i
    simp [laplacianVec, laplacian]
  map_add' k k' := by
    funext v i
    simp only [laplacianVec, laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring

/-- The number of labellings with harmonic coordinates is a power of two. -/
theorem TwistedQuad.exists_card_harmonic_eq_pow {r : ℕ} (G : MultiGraph V E) :
    ∃ j : ℕ, Nat.card {k : V → Fin r → ZMod 2 // ∀ i, IsHarmonic G (fun v => k v i)} = 2 ^ j := by
  classical
  have hcard : Nat.card {k : V → Fin r → ZMod 2 // ∀ i, IsHarmonic G (fun v => k v i)} =
      Nat.card (laplacianHom (r := r) G).ker := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)
    rw [AddMonoidHom.mem_ker, ← laplacianVec_eq_zero_iff]
    exact ⟨fun h => funext h, fun h v => congrFun h v⟩
  have hdvd := AddSubgroup.card_addSubgroup_dvd_card (laplacianHom (r := r) G).ker
  rw [Nat.card_eq_fintype_card (α := V → Fin r → ZMod 2), Fintype.card_fun, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, ← pow_mul] at hdvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨j, hcard.trans hj⟩

/-- **The planar values of `Q_g` are powers of two**, for `g(0) = 0`. -/
theorem TwistedQuad.exists_partitionFunction_eq_pow {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2}
    (hg : g 0 = 0) (G : MultiGraph V E) (hG : G.IsPlane) :
    ∃ j : ℕ, partitionFunction G (twistedQuad r g) = 2 ^ j := by
  obtain ⟨j, hj⟩ := exists_card_harmonic_eq_pow (r := r) G
  refine ⟨r * Fintype.card V + j, ?_⟩
  rw [partitionFunction_twistedQuad_of_isPlane hg G hG, hj, pow_add]
  push_cast
  rfl

end Kernel

/-! ### Finite type -/

/-- **`Q_g` has finite type over `ℚ`**, for `g(0) = 0`: the Gram matrices of its gadget values
have entries that are powers of two. -/
theorem finiteType_twistedQuad_rat {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0) :
    FiniteType ((twistedQuad r g).map (Int.cast : ℤ → ℚ)) := by
  intro n m occ hocc
  classical
  refine SymPlGH.finite_projectiveRays_of_coordinateUnitGram (Rat.castHom ℂ) (RingHom.id ℚ)
    (fun a => by simp) twoPowers twoPowers_fg _ ?_
  rintro a ⟨_, ⟨V, E, _, _, G, ⟨dG⟩, rfl⟩, rfl⟩ b ⟨_, ⟨W, F, _, _, H, ⟨dH⟩, rfl⟩, rfl⟩
  rw [sum_conj_identifyTerminals_mul (RingHom.id ℚ) occ hocc, ← conjEdgeValue_glueGraph,
    conjEdgeValue_id, partitionFunction_map_intCast]
  obtain ⟨j, hj⟩ := exists_partitionFunction_eq_pow hg (glueGraph G H) (glueGraph_isPlane dG dH)
  rw [hj]
  exact Or.inr ⟨twoUnit ^ j, twoPowers.pow_mem (Subgroup.subset_closure (by simp)) _,
    by simp [twoUnit]⟩

/-- **`Q_g` has finite type**, over `ℂ`, for `g(0) = 0`. -/
theorem finiteType_twistedQuad {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0) :
    FiniteType ((twistedQuad r g).map (Int.cast : ℤ → ℂ)) := by
  have e : (twistedQuad r g).map (Int.cast : ℤ → ℂ) =
      ((twistedQuad r g).map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) := by
    ext x y; simp
  rw [e, finiteType_iff_ordinaryFRT, SymPlGH.FiniteType.ordinaryFRT_map_iff,
    ← finiteType_iff_ordinaryFRT]
  exact finiteType_twistedQuad_rat hg

end SymPlGH.Paper
