module

public import SymPlGH.Paper.Standalone.CSPHard.Main

/-!
# `Q = Q̃` (Lemma 27.14)

If `Pl-#CSP(𝓕)` is not `#P`-hard (for a signature set closed under conjugate
mirror images, over an exact field closed under conjugation, with a strict
Ising gadget), then for the groups of the tied Ising family every gadget value
`Q` in general position equals `Q̃`: its Walsh transform is
`∏ᵢ φ_{g(i)}(α^{(i)})`, with the functions `φ_g` read from the factorization of
its one-constraint network (`prodFn`), for every such factorization.

`walshFn_eq_prodFn_of_cut` is the class-level form: for a plane class with
absorbing cut binaries, a member in general position whose one-bit signatures
satisfy the matchgate identities equals its product form.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.WalshProduct

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Paper.Standalone.CSPHard
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube)
open SymPlGH.Bridge
open scoped ComplexConjugate Classical

variable {e : ℕ} {G : Type} [Fintype G] {group : Fin e → G}

/-- **`Q = Q̃` in a plane class with cut binaries.** A member `Q` in general
position (Walsh transform nonzero at constant labels exactly at the tuples of
sum zero, and one at the zero tuple), with a factorization `F₁` of its
one-constraint network whose one-bit signatures satisfy the matchgate
identities, has Walsh transform `prodFn F₁`. -/
theorem walshFn_eq_prodFn_of_cut (C : PlaneClass group) (he : 0 < e) (hcut : CutBinaries C)
    {n : ℕ} {Q : Cycles.Tensor e} (hQ : Q ∈ C.mem n)
    (hev : ∀ as : List (Cube e), as.length = n → (∀ x ∈ as, IsConst group x) →
      (walshL as Q ≠ 0 ↔ listSum as = cube0))
    (hone : walshL (List.replicate n cube0) Q = 1)
    (F₁ : (oneNet n).Factorization group (fun _ => walshFn n Q))
    (hmg : ∀ g, CaiFuMatchgateIdentities (phi F₁ g)) :
    walshFn n Q = prodFn F₁ := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · funext α
    have hα : List.ofFn α = List.replicate 0 cube0 := by simp
    simp only [walshFn, hα, hone, prodFn]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    have : (Finset.univ.filter fun k : Fin 0 => α k i = true) = ∅ := by
      ext k; exact k.elim0
    rw [this, phi_empty]
  have hA : NormalFn group n (walshFn n Q) := C.normalFn hQ hev hone
  refine eq_prodFn_of_pairings F₁ hmg ?_ ?_
  · have hQ2 : ∀ c, ∃ Q' ∈ C.mem ((glueNet n).ar c),
        glueFn (walshFn n Q) (mirrorFn (walshFn n Q)) c = fun α => walshL (List.ofFn α) Q' := by
      intro c
      cases c
      · exact ⟨Q, hQ, rfl⟩
      · exact ⟨mirrorT Q, C.mirror hQ, mirrorFn_walshFn Q⟩
    have hA2 : ∀ c, NormalFn group ((glueNet n).ar c)
        (glueFn (walshFn n Q) (mirrorFn (walshFn n Q)) c) := by
      intro c
      cases c
      · exact hA
      · exact hA.mirror
    exact norm_eq_prodFn hA F₁ (Classical.choice (nonempty_factorization hcut he _
      (planeNetGlueNet h1) _ hQ2 hA2))
  · exact pairing_realizable hA F₁ (fun ops hops =>
      Classical.choice (nonempty_factorization hcut he _ (planeNetLadderP ops h1 hops) _
        (fun _ => ⟨Q, hQ, rfl⟩) fun _ => hA))

/-- **Lemma 27.14** (`Q = Q̃`). Let `𝓕` be a finite signature set on `𝔽₂ᵉ`,
`e ≥ 1`, over an exact field closed under conjugation, closed under conjugate
mirror images, with a gadget value `c ∏ⱼ rⱼ^{[xⱼ ≠ yⱼ]}`, `c ≠ 0`,
`0 < rⱼ < 1`. If `Pl-#CSP(𝓕)` is not `#P`-hard, then for the groups `grp` of
the tied Ising family of its binary gadget values, every gadget value `Q` in
general position equals `Q̃`: for every factorization `F₁` of its
one-constraint network, `Ŵ(Q)(α₁, …, αₙ) = ∏ᵢ φ_{g(i)}(α^{(i)})` for all
labels. -/
theorem lemma_27_14 (F : ExactFieldPresentation) {e d : ℕ} (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) (he : 0 < e)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F) (mirror : MirrorClosed F cube atoms)
    (strict : ∃ f : Cycles.Tensor e, GenPal (coeffField F) (atomTensors F cube atoms) 2 f ∧
      ∃ (c : ℂ) (r : Fin e → ℝ), c ∈ coeffField F ∧ c ≠ 0 ∧ (∀ j, 0 < r j ∧ r j < 1) ∧
        ∀ x y : Cube e, f [x, y] = c * (PlanarHom.Boolean.tensor r x y : ℂ))
    (nh : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K),
      Function.Surjective grp ∧ frame.matrices = frameZero F (atomTensors F cube atoms) ∧
      ∀ {n : ℕ} {Q : Cycles.Tensor e}, GenMem grp (coeffField F) (atomTensors F cube atoms) n Q →
        (∀ as : List (Cube e), as.length = n → (∀ x ∈ as, IsConst grp x) →
          (walshL as Q ≠ 0 ↔ listSum as = cube0)) →
        walshL (List.replicate n cube0) Q = 1 →
        ∀ F₁ : (oneNet n).Factorization grp (fun _ => walshFn n Q),
          ∀ α : Fin n → Cube e, walshL (List.ofFn α) Q =
            ∏ i, phi F₁ (grpOf grp i) (Finset.univ.filter fun k => α k i = true) := by
  obtain ⟨f, hf, c, r, hc, hc0, hstrict, read⟩ := strict
  let pal := atomTensors F cube atoms
  have hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F := fun hf => atomTensors_val F cube atoms hf
  have hg : GenPal (coeffField F) pal 2 (fun l => c⁻¹ * f l) :=
    GenPal.smul c⁻¹ ((coeffField F).inv_mem hc) hf
  have hval : ∀ x y : Cube e, c⁻¹ * f [x, y] ∈ coeffField F := fun x y =>
    (GenFree.to_gen_mem (PumpOne.GenPal.to_gen_free' (fun _ : Fin e => ()) hg)).val hS hpal [x, y] rfl
  choose A hA using fun x y => RingHom.mem_fieldRange.mp (hval x y)
  let Am : CubeMatrix e F.K := fun x y => A x y
  have member : Am ∈ frameZero F pal := mem_frameZero_of_genPal hg fun x y => (hA x y).symm
  have half := uniformHalf_mem_frameZero F pal Am member r hstrict fun x y => by
    change F.complexEmbedding (A x y) = _
    rw [hA x y, read x y, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  obtain ⟨m, grp, frame, surj, hframe⟩ :=
    exists_frame_of_half (cspPresentation F atoms) nh F pal cube
      (csp_atom_access F cube atoms mirror) hS hpal half
  refine ⟨m, grp, frame, surj, hframe, fun {n} {Q} hQ hev hone F₁ α => ?_⟩
  let C := PlaneClass.ofFrame F pal hS hpal frame hframe
  have base := baseAccessTo_of_atoms (cspPresentation F atoms) he F pal cube
    (csp_atom_access F cube atoms mirror) hS hpal grp frame hframe
  have hmg := matchgate_extraction_to (cspPresentation F atoms) nh grp C pal
    (fun _ _ => Iff.rfl) F rfl cube (fun _ => base) (cut_binaries C) n Q hQ hev hone F₁
  have heq := walshFn_eq_prodFn_of_cut C he (cut_binaries C) hQ hev hone F₁ hmg
  exact congrFun heq α

end SymPlGH.Paper.WalshProduct
