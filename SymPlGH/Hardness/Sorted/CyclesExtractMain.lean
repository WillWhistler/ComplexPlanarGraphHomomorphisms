module

public import SymPlGH.Hardness.Sorted.CyclesExtractReduction
public import SymPlGH.Hardness.Sorted.CyclesExtractZero
public import SymPlGH.Hardness.Sorted.CyclesAccess
public import SymPlGH.Hardness.Sorted.CyclesAugMain
public import SymPlGH.Even.Direct.CodeCoordinates
public import SymPlGH.Structure.Sheet.Extension

/-!
# Lemma 27.12 from the factorization of plane networks

See Lemma 27.12. If every plane network over a class with cut
binaries factorizes (`PlaneFactorization`), the one-bit signatures of every
normalized member of a class generated over an exact field, with base
access (at positive cube dimension) to a host that is not hard, satisfy the
Cai–Fu matchgate identities (`matchgateExtraction_of`). Otherwise the
extraction reduction makes the host hard: the one-bit signature and the
Ising ratio read from the factorizations lie in an exact overfield
(`phi_isAlgebraic`), and the Boolean source of that field reduces to the
host (`exists_extractionReduction`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Statement SymPlGH.Bridge SymPlGH.Problem SymPlGH.Problem.CSP
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical

variable {e : ℕ} {G : Type}

/-- The one-bit signatures of a factorization of a class member are algebraic. -/
theorem phi_isAlgebraic {group : Fin e → G} (C : PlaneClass group) (F : ExactFieldPresentation)
    (exact : C.coeff = F.complexEmbedding.fieldRange) {k : ℕ} {T : Tensor e} (hT : T ∈ C.mem k)
    (F₁ : (oneNet k).Factorization group (fun _ => walshFn k T)) (g : Net.Grp group)
    (S : Finset (Fin k)) : IsAlgebraic ℚ (phi F₁ g S) := by
  have hm : 0 < mult group g.1 := by
    obtain ⟨i, hi⟩ := g.2
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine IsAlgebraic.of_pow hm ?_
  have hpow : phi F₁ g S ^ mult group g.1 = (oneNet k).wt (fun _ => walshFn k T) (etaS group g.1 S) :=
    F₁.coeff_pow_eq g S
  rw [hpow]
  have hmem : (oneNet k).wt (fun _ => walshFn k T) (etaS group g.1 S) ∈ C.coeff := by
    unfold Net.wt
    split_ifs
    · exact C.coeff.prod_mem fun c _ => walshL_mem C.coeff _ fun l hl => C.val hT l (hl.trans (by simp [oneNet]))
    · exact C.coeff.zero_mem
  rw [exact] at hmem
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hmem
  rw [← hy]
  exact F.isAlgebraic_complexEmbedding y

/-- Ring homomorphisms preserve the matchgate identities. -/
theorem caiFuMatchgateIdentities_forward {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (φ : Finset (Fin n) → K) (h : CaiFuMatchgateIdentities φ) :
    CaiFuMatchgateIdentities (fun S => f (φ S)) := by
  intro a b
  have := congrArg f (h a b)
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero] using this

/-- **(Lemma 27.12) from the factorization of plane networks**, with base access
at positive cube dimension. -/
theorem matchgateExtraction_of (PF : PlaneFactorization) :
    ∀ {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
      (_notHard : ¬ SymPlGH.GHStatement.IsTuringHard host)
      {e : ℕ} {G : Type} [Fintype G] (group : Fin e → G) (C : PlaneClass group) (pal : ℕ → Set (Tensor e))
      (_generated : ∀ n f, f ∈ C.mem n ↔ GenMem group C.coeff pal n f)
      (F : ExactFieldPresentation)
      (_exact : C.coeff = F.complexEmbedding.fieldRange)
      {d : ℕ} (cube : Fin d ≃ Cube e),
      (0 < e → BaseAccess host group F pal cube) → CutBinaries C →
      ∀ (n : ℕ), ∀ Q ∈ C.mem n,
        (∀ as : List (Cube e), as.length = n → (∀ x ∈ as, IsConst group x) →
          (walshL as Q ≠ 0 ↔ listSum as = cube0)) →
        walshL (List.replicate n cube0) Q = 1 →
        ∀ F₁ : (oneNet n).Factorization group (fun _ => walshFn n Q),
          ∀ g, CaiFuMatchgateIdentities (phi F₁ g) := by
  intro h host notHard e G _ group C pal generated F exact d cube access hcut n Q hQ hev hone F₁ g
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact matchgate_of_dim_zero group F₁ g
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro a b
    have hab : symmDiff a b = ∅ := by ext i; exact i.elim0
    simp [hab]
  by_contra hnot
  apply notHard
  have acc := access he
  have hAQ : NormalFn group n (walshFn n Q) := C.normalFn hQ hev hone
  let F₁W : (oneNet 2).Factorization group (fun _ => walshFn 2 (isingT group g.1)) :=
    Classical.choice (nonempty_factorization hcut he _ (planeNetOneNet (by norm_num)) _
      (fun _ => ⟨isingT group g.1, isingT_mem C g.1, rfl⟩) fun _ => normalFn_isingT C g.1)
  set ρ := phi F₁W g Finset.univ with hρdef
  obtain ⟨h1ρ, hzρ, hz4ρ⟩ := isingRatio_ok ρ (norm_phi_isingT g F₁W)
  let v : Finset (Fin n) ⊕ Unit → ℂ := Sum.elim (phi F₁ g) (fun _ => ρ)
  have alg : ∀ x, IsAlgebraic ℚ (v x) := by
    rintro (S | _)
    · exact phi_isAlgebraic C F exact hQ F₁ g S
    · exact phi_isAlgebraic C F exact (isingT_mem C g.1) F₁W g Finset.univ
  obtain ⟨FB, old, w, hold, hw⟩ := SymPlGH.Record.Direct.exists_overfieldValues F v alg
  let P2 : Presentation 2 := exactPresentation FB ⟨[], []⟩
  have : CharZero P2.K := algebraRat.charZero P2.K
  let ιB : P2.K →+* ℂ := FB.complexEmbedding
  let φ' : Finset (Fin n) → P2.K := fun S => w (Sum.inl S)
  let ρ' : P2.K := w (Sum.inr ())
  have hφ : ∀ S, ιB (φ' S) = phi F₁ g S := fun S => hw (Sum.inl S)
  have hρ : ιB ρ' = phi F₁W g Finset.univ := hw (Sum.inr ())
  have hρ1 : 1 + ρ' ≠ 0 := by
    intro h0
    apply h1ρ
    have := congrArg ιB h0
    rw [map_add, map_one, map_zero, hρ] at this
    exact this
  have h0 : φ' ∅ ≠ 0 := by
    intro h0
    have := congrArg ιB h0
    rw [hφ, phi_empty, map_zero] at this
    exact one_ne_zero this
  have hzmap : ιB ((1 - ρ') / (1 + ρ')) = (1 - ρ) / (1 + ρ) := by
    rw [map_div₀, map_sub, map_add, map_one, hρ]
  have hs : (1 + ρ') / 4 ≠ 0 := div_ne_zero hρ1 (by norm_num)
  have hz : (1 - ρ') / (1 + ρ') ≠ 0 := by
    intro h0
    apply hzρ
    rw [← hzmap, h0, map_zero]
  have hz4 : ((1 - ρ') / (1 + ρ')) ^ 4 ≠ 1 := by
    intro h0
    apply hz4ρ
    rw [← hzmap, ← map_pow, h0, map_one]
  have notMatchgate : ¬ CaiFuMatchgateIdentities φ' := by
    intro hmg
    apply hnot
    have hmap : (fun S => ιB (φ' S)) = phi F₁ g := funext hφ
    rw [← hmap]
    exact caiFuMatchgateIdentities_forward ιB φ' hmg
  have hseed : ∀ h t, seedW g.1 h t ∈ C.coeff := by
    intro h t
    unfold seedW
    split_ifs
    · exact C.coeff.one_mem
    · exact C.coeff.zero_mem
    · exact half_mem _
  obtain ⟨Pal, B, accP, hP⟩ := exists_extractionPalette host group C pal generated F exact cube acc hQ
    (seedW g.1) (isingW g.1) hseed (isingW_mem C g.1)
  have hQval : ∀ l : List (Cube e), l.length = n → Q l ∈ coeffField F := by
    intro l hl
    rw [coeffField, ← exact]
    exact C.val hQ l hl
  have hwI : ∀ h t, isingW g.1 h t ∈ coeffField F := by
    intro h t
    rw [coeffField, ← exact]
    exact isingW_mem C g.1 h t
  have : NeZero d := ⟨by
    intro hd
    subst hd
    exact (cube.symm (fun _ => false)).elim0⟩
  let θ : F.K →ₗ[ℚ] P2.K := old.toLinearMap
  have hθ : ∀ z, ιB (θ z) = F.complexEmbedding z := hold
  obtain ⟨reduce⟩ := exists_extractionReduction C F₁ g F₁W P2 ιB φ' ρ' hcut he PF hn hQ hAQ hφ hρ hρ1 h0
    F cube Pal B hP hQval hwI host accP θ hθ
  exact isTuringHard_of_extractionQueryZ P2 φ' ((1 + ρ') / 4) ((1 - ρ') / (1 + ρ')) hs hz hz4
    notMatchgate host reduce

/-- **(Lemma 27.12)**, in the form of `MatchgateExtraction`, from the factorization
of plane networks. -/
theorem matchgateExtraction_of_planeFactorization (PF : PlaneFactorization) : MatchgateExtraction := by
  intro h host notHard e G _ group C pal generated F exact d cube access
  exact matchgateExtraction_of PF host notHard group C pal generated F exact cube (fun _ => access)

end SymPlGH.Hardness.Sorted.Cycles.Extract
