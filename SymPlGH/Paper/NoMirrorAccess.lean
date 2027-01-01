module

public import SymPlGH.Paper.NoMirrorGadgetBinaries
public import SymPlGH.Paper.Standalone.CSPHard.Frame
public import SymPlGH.Paper.Standalone.CSPHard.Atoms

@[expose] public section

attribute [local simp] Function.swap

/-!
# Access without conjugate mirrors, and the tied frame of a planar #CSP

The gadgets of a palette without conjugate mirrors (`GenPal`) are realized
over its atoms, the ternary equality and the zero binary
(`GenPal.realized_atoms`); with atom access to a plane Holant problem `T`
(`AtomAccessTo`, atoms, `eq3` and zero on the left), a palette holding atoms
and finitely many binary gadget values has access to `T`
(`holantAccess_of_frameActual`). The planar `#CSP` of a signature set has atom
access (`csp_atom_access`), with no closure of the set under conjugate mirrors
and no conjugation-closed field. So, if `T` is not `#P`-hard and the uniform
half point lies in the all-ones component of the frame of the binary gadget
values, that frame carries a tied binary frame (`exists_frame_of_half`).
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.NoMirror

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Paper.Standalone.CSPHard
open SymPlGH.Hardness.Ordinary.Channel SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Bridge.PaletteFormalBoundary SymPlGH.Reduction.Exact
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles
open PlanarHom.Complexity.MixedCode PlanarHom.ProductCompatibility PlanarHom.Structures
open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped Classical Matrix ComplexConjugate

section Realize

open SymPlGH.Statement

variable {e d : ℕ} {F : Type} [Field F] {cube : Fin d ≃ Cube e} {emb : F →+* ℂ}

/-- An atom, `eq3`, or the zero binary. -/
def AtomTensor (pal : ℕ → Set (Tensor e)) (n : ℕ) (f : Tensor e) : Prop :=
  f ∈ pal n ∨ (n = 3 ∧ f = eq3) ∨ (n = 2 ∧ f = fun _ => 0)

/-- **Gadgets are realized over atoms, `eq3` and zero.** -/
theorem GenPal.realized_atoms {S : Subfield ℂ} {pal : ℕ → Set (Tensor e)}
    (hS : ∀ z ∈ S, z ∈ Set.range emb) {n : ℕ} {f : Tensor e} (h : GenPal S pal n f) :
    ∃ L : List ((_ : ℕ) × Tensor e), (∀ x ∈ L, AtomTensor pal x.1 x.2) ∧
      ∀ palette : Palette F d, IdentityRight palette →
        (∀ x ∈ L, LeftHas cube emb palette x.1 x.2) → Realized cube emb palette n f := by
  induction h with
  | @atom n f hf =>
    refine ⟨[⟨n, f⟩], fun x hx => ?_, fun P _ hL => .of_leftHas (hL ⟨n, f⟩ (by simp))⟩
    rw [List.mem_singleton.mp hx]
    exact Or.inl hf
  | equality =>
    refine ⟨[⟨3, eq3⟩], ?_, fun P _ hL => .of_leftHas (hL ⟨3, eq3⟩ (by simp))⟩
    simp only [List.mem_singleton, forall_eq]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | congr _ hfg ih =>
    obtain ⟨L, hB, hR⟩ := ih
    exact ⟨L, hB, fun P I hL => (hR P I hL).congr hfg⟩
  | @smul n f c hcS _ ih =>
    obtain ⟨L, hB, hR⟩ := ih
    by_cases hc : c = 0
    · subst hc
      refine ⟨⟨2, fun _ => 0⟩ :: L, ?_, fun P I hL => ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact hB x hx
      · exact Realized.zero I (.of_leftHas (hL ⟨2, fun _ => 0⟩ (by simp)))
          (hR P I fun x hx => hL x (List.mem_cons_of_mem _ hx))
    · obtain ⟨c₀, rfl⟩ := hS c hcS
      have hc₀ : c₀ ≠ 0 := fun h => hc (by rw [h, map_zero])
      exact ⟨L, hB, fun P I hL => (hR P I hL).smul c₀ hc₀⟩
  | juxt _ _ ihf ihg =>
    obtain ⟨L₁, hB₁, hR₁⟩ := ihf
    obtain ⟨L₂, hB₂, hR₂⟩ := ihg
    refine ⟨L₁ ++ L₂, fun x hx => ?_, fun P I hL => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hB₁ x hx
      · exact hB₂ x hx
    · exact (hR₁ P I fun x hx => hL x (List.mem_append_left _ hx)).juxt
        (hR₂ P I fun x hx => hL x (List.mem_append_right _ hx))
  | contract _ ih =>
    obtain ⟨L, hB, hR⟩ := ih
    exact ⟨L, hB, fun P I hL => (hR P I hL).contract I⟩
  | rotate _ ih =>
    obtain ⟨L, hB, hR⟩ := ih
    exact ⟨L, hB, fun P I hL => (hR P I hL).rotate⟩

end Realize

section Access

variable {e d : ℕ}

/-- The values of an atom, `eq3` or zero lie in the coefficient field. -/
theorem atomTensor_mem {S : Subfield ℂ} {pal : ℕ → Set (Cycles.Tensor e)}
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n → f l ∈ S)
    {n : ℕ} {g : Cycles.Tensor e} (hg : AtomTensor pal n g) :
    ∀ l : List (Cube e), l.length = n → g l ∈ S := by
  intro l hl
  rcases hg with h | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hpal h l hl
  · unfold eq3; split_ifs <;> simp [S.one_mem, S.zero_mem]
  · exact S.zero_mem

/-- **Atom access to `T`**: every finite palette over `F` whose left
signatures are atoms, `eq3` or the zero binary (read through the complex
embedding on the cube colours), with the identity on the right, has access to
`T`. -/
def AtomAccessTo {d' : ℕ} (T : Presentation d') (F : ExactFieldPresentation)
    (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e) : Prop :=
  ∀ pal' : Palette F.K d,
    (∀ σ ∈ pal'.left, ∃ f : Cycles.Tensor e, AtomTensor pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l) →
    (∀ σ ∈ pal'.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) →
    HolantAccess T (exactPresentation F pal')

/-- **Atoms and gadget binaries.** With atom access, a palette whose left
signatures are atom readings or finitely many binary gadget values
(`frameActual`), with identity binaries on the right, has access. -/
theorem holantAccess_of_frameActual {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e)
    (access : AtomAccessTo T F pal cube)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    {b : ℕ} (Ms : Fin b → CubeMatrix e F.K) (hMs : ∀ l, Ms l ∈ frameActual F pal)
    (pal' : SymPlGH.Statement.Palette F.K d)
    (hleft : ∀ σ ∈ pal'.left, (∃ f : Cycles.Tensor e, AtomTensor pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l) ∨
        ∃ l, σ = cubeSig F cube (Ms l))
    (hright : ∀ σ ∈ pal'.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) :
    HolantAccess T (exactPresentation F pal') := by
  let ι := F.complexEmbedding
  choose f hf hfM using fun l => binCoord_mem_repSet (hMs l)
  have hS' : ∀ z ∈ coeffField F, z ∈ Set.range ι := fun z hz => RingHom.mem_fieldRange.mp hz
  choose Ls hLs hRe using fun l =>
    GenPal.realized_atoms (emb := ι) (cube := cube) (F := F.K) hS' (hf l)
  let base : List ((_ : ℕ) × Cycles.Tensor e) := (List.ofFn Ls).flatten
  have hbase : ∀ x ∈ base, AtomTensor pal x.1 x.2 := by
    intro x hx
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hL
    exact hLs l x hxL
  let IsAtomSig : SymPlGH.Statement.Signature F.K d → Prop := fun σ => ∃ f : Cycles.Tensor e,
    AtomTensor pal σ.arity f ∧
    ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor ι cube σ l
  let atomSigs := pal'.left.filter fun σ => decide (IsAtomSig σ)
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    atomTensor_mem hpal (Or.inr (Or.inl ⟨rfl, rfl⟩)) l hl
  let eqSig := PumpOne.sigOf F cube 3 eq3
  let Q : SymPlGH.Statement.Palette F.K d :=
    ⟨base.map (fun x => PumpOne.sigOf F cube x.1 x.2) ++ [eqSig] ++ atomSigs,
      [idSig F.K d] ++ pal'.right⟩
  have accQ : HolantAccess T (exactPresentation F Q) := by
    refine access Q (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rcases List.mem_append.mp hσ with hσ | hσ
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hσ
          exact ⟨x.2, hbase x hx, fun l hl =>
            PumpOne.signatureTensor_sigOf F cube x.1 x.2 (atomTensor_mem hpal (hbase x hx)) l hl⟩
        · rw [List.mem_singleton.mp hσ]
          exact ⟨eq3, Or.inr (Or.inl ⟨rfl, rfl⟩), fun l hl =>
            PumpOne.signatureTensor_sigOf F cube 3 eq3 eqMem l hl⟩
      · exact of_decide_eq_true (List.mem_filter.mp hσ).2
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rw [List.mem_singleton.mp hσ]; exact idSig_right
      · exact hright σ hσ
  have idR : IdentityRight Q := ⟨⟨0, by simp [paletteSide, Q]⟩, rfl, fun a => rfl⟩
  have realized : ∀ l, Realized cube ι Q 2 (f l) := by
    intro l
    refine hRe l Q idR fun x hx => ?_
    have hxb : x ∈ base := List.mem_flatten.mpr ⟨Ls l, List.mem_ofFn.mpr ⟨l, rfl⟩, hx⟩
    exact PumpOne.leftHas_of_mem cube ι Q (σ := PumpOne.sigOf F cube x.1 x.2)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hxb, rfl⟩)))
      (fun a => PumpOne.sigOf_table F cube x.1 x.2 (atomTensor_mem hpal (hbase x hxb)) a)
  let mSig : Fin b → SymPlGH.Statement.Signature F.K d := fun l => cubeSig F cube (Ms l)
  have acc2 := holantAccess_extend_realized T (exactPresentation F Q) ι cube
    (List.ofFn mSig) (fun σ hσ => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
      refine ⟨f l, realized l, fun a => ?_⟩
      simp only [mSig, toB, List.ofFn_succ, List.ofFn_zero]
      exact (hfM l _ _).symm) accQ
  refine holantAccess_of_subPalette T F (Q.extend (List.ofFn mSig) []) pal' (fun σ hσ => ?_)
    (fun σ hσ => ?_) acc2
  · rcases hleft σ hσ with hA | ⟨l, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_filter.mpr ⟨hσ, decide_eq_true hA⟩))
    · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨l, rfl⟩)
  · exact List.mem_append_left _ (List.mem_append_right _ hσ)

end Access

section CSP

variable {e d : ℕ}

/-- **Atom access for the planar #CSP**: every finite palette whose left
signatures are atoms of a signature set on `𝔽₂ᵉ`, the ternary equality or the
zero binary, with the identity binary on the right, reduces to
`Pl-#CSP(atoms)`. No closure under conjugate mirrors is assumed. -/
theorem csp_atom_access (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) :
    AtomAccessTo (cspPresentation F atoms) F (atomTensors F cube atoms) cube := by
  intro pal' hleft hright
  let T := cspPresentation F atoms
  let pal1 : Palette F.K d := (cspPalette atoms).extend [binaryOfColours (idTable F.K d)] []
  let pal2 : Palette F.K d := pal1.extend [binaryOfColours (0 : Fin d → Fin d → F.K)] []
  let base : ProgramRecovery (planeInputBitEncoding T) (planeInputBitEncoding T)
      (valueBitEncoding T) (valueBitEncoding T) (planarHolantTarget T) (planarHolantTarget T) :=
    { transformProgram := Program.identity (planeInputBitEncoding T)
      recoverProgram := projectSecond (planeInputBitEncoding T) (valueBitEncoding T)
      correct := fun _ => rfl }
  have acc0 : HolantAccess T T := ⟨base.toStructuredFiniteQuery 0⟩
  have acc1 : HolantAccess T (exactPresentation F pal1) :=
    holantAccess_extend_realized T T F.complexEmbedding cube _ (fun σ hσ => by
      rw [List.mem_singleton.mp hσ]
      exact idTable_realized F cube atoms) acc0
  have acc2 : HolantAccess T (exactPresentation F pal2) := by
    refine holantAccess_interpolate T F pal1 (idTable F.K d) 0 (by simp [pal1, Palette.extend])
      ⟨eqSig F.K d, by simp [pal1, Palette.extend, cspPalette], rfl, fun _ => rfl⟩
      ⟨Extract.idSig F.K d, by simp [pal1, Palette.extend, cspPalette], rfl, fun _ => rfl⟩
      (fun _ _ _ => rfl) ?_ acc1
    refine hasProductMaps_of_compatible _ _ fun xs ys hlen _ _ _ => ?_
    simp only [Pi.zero_apply, List.map_const', List.prod_replicate, hlen]
  have atom : ∀ {σ : SymPlGH.Statement.Signature F.K d} {f : Cycles.Tensor e},
      f ∈ atomTensors F cube atoms σ.arity →
      (∀ l : List (Cube e), l.length = σ.arity → f l =
        signatureTensor F.complexEmbedding cube σ l) →
      σ ∈ atoms := by
    intro σ f hf hread
    obtain ⟨σ₀, h₀, har, rfl⟩ := hf
    have : σ = σ₀ := signature_eq_of_signatureTensor F.complexEmbedding cube har.symm
      fun l hl => (hread l hl).symm
    exact this ▸ h₀
  refine holantAccess_of_subPalette T F pal2 pal' (fun σ hσ => ?_) (fun σ hσ => ?_) acc2
  · obtain ⟨f, hf, hread⟩ := hleft σ hσ
    simp only [pal2, pal1, Palette.extend, cspPalette, List.append_assoc, List.mem_append,
      List.singleton_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hf with hf | ⟨har, rfl⟩ | ⟨har, rfl⟩
    · exact Or.inl (atom hf hread)
    · refine Or.inr (Or.inl (Or.inl
        (signature_eq_of_signatureTensor F.complexEmbedding cube har fun l hl => ?_)))
      rw [← hread l hl, signatureTensor_eqSig F cube l (hl.trans har)]
    · refine Or.inr (Or.inr
        (signature_eq_of_signatureTensor F.complexEmbedding cube har fun l hl => ?_))
      rw [← hread l hl, signatureTensor_zero]
  · obtain ⟨har, htab⟩ := hright σ hσ
    simp only [pal2, pal1, Palette.extend, cspPalette, List.append_nil, List.mem_singleton]
    obtain ⟨n, t⟩ := σ
    dsimp only at har htab
    subst har
    simp only [Extract.idSig, SymPlGH.Statement.Signature.mk.injEq, heq_eq_eq, true_and]
    funext x
    exact htab x

end CSP

section Frame

variable {e d : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- **The positive points of the frame are in the nonnegative class**, given
balanced access of every finite family of binary gadget values to a plane
Holant problem `T` that is not #P-hard. -/
theorem classify_frameZero_to {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (notHard : ¬ SymPlGH.Statement.IsTuringHard T)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e))
    (access : ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ frameActual F pal) →
      BalancedAccessTo T F M (fun _ => 0)) :
    ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones →
      NonnegativeClass (Q.map (Rat.castHom ℝ)) := by
  intro Q pos symm member
  obtain ⟨b, M, hM, hsub⟩ := exists_mixed_allOnes F pal
  exact classify_positive_mixedPoint_to T F M (fun _ => 0)
    (Fin.elim0 : Fin 0 → Fin 3 → Fin b) notHard
    (fun l => l.elim0) (access b M hM) Q pos symm (hsub member)

/-- **The positive tests of the frame of the binary gadget values** through a plane
Holant target that is not #P-hard, from the uniform half point. -/
theorem chart_frameZero_to {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (notHard : ¬ SymPlGH.Statement.IsTuringHard T)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e))
    (half : uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones)
    (access : ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ frameActual F pal) →
      BalancedAccessTo T F M (fun _ => 0)) :
    ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones →
      ∃ (σ : Fin e → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * PlanarHom.Boolean.tensor σ x y :=
  PumpOne.chart_of_classify F (frameZero F pal) frameZero_ones
    (fun _ a _ b => frameZero_hadamard a b) half
    (classify_frameZero_to T notHard F pal access)

/-- **Balanced access of the binary gadget values to a target**: with atom
access to `T`, the balanced plane graphs over every finite family of binary
gadget values reduce to `T`. -/
theorem balancedAccessTo_frameActual_of_atoms {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e)
    (access : AtomAccessTo T F pal cube)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F) :
    ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ frameActual F pal) →
      BalancedAccessTo T F M (fun _ => 0) := by
  intro b M hM
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    atomTensor_mem hpal (Or.inr (Or.inl ⟨rfl, rfl⟩)) l hl
  let eqS := PumpOne.sigOf F cube 3 eq3
  let pal' : SymPlGH.Statement.Palette F.K d :=
    ⟨List.ofFn (fun l => cubeSig F cube (M l)) ++ [eqS],
      [SymPlGH.Hardness.Ordinary.Moments.idSig F.K d]⟩
  have acc := holantAccess_of_frameActual T F pal cube access hpal M hM pal'
    (fun σ hσ => by
      rcases List.mem_append.mp hσ with hσ | hσ
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
        exact Or.inr ⟨l, rfl⟩
      · rw [List.mem_singleton.mp hσ]
        exact Or.inl ⟨eq3, Or.inr (Or.inl ⟨rfl, rfl⟩), fun l hl =>
          PumpOne.signatureTensor_sigOf F cube 3 eq3 eqMem l hl⟩)
    (fun σ hσ => by rw [List.mem_singleton.mp hσ]; exact idSig_right)
  refine balancedAccessTo_of_holantAccess T F cube M pal'
    (fun l => ⟨cubeSig F cube (M l), ?_, rfl, fun x => rfl⟩)
    ⟨eqS, ?_, rfl, fun x => ?_⟩ ⟨SymPlGH.Hardness.Ordinary.Moments.idSig F.K d, ?_, rfl,
      fun x => rfl⟩ acc
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨l, rfl⟩)
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · apply F.complexEmbedding.injective
    show F.complexEmbedding ((PumpOne.sigOf F cube 3 eq3).table x) = _
    rw [PumpOne.sigOf_table F cube 3 eq3 eqMem]
    simp only [toB, eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
      EmbeddingLike.apply_eq_iff_eq]
    split_ifs <;> simp_all
  · exact List.mem_singleton_self _

/-- **The tied Ising frame from nonhardness of a target.** Let a palette on
`𝔽₂ᵉ` with values in the coefficient field have atom access to a plane Holant
problem `T` that is not #P-hard, and let the uniform contraction
`W(1/2)^{⊗e}` lie in the all-ones component of the frame of its binary gadget
values. Then there are tie classes of the bits and a tied binary frame on them
whose matrices are exactly this frame. -/
theorem exists_frame_of_half {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (notHard : ¬ SymPlGH.Statement.IsTuringHard T) (F : ExactFieldPresentation)
    (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e) (access : AtomAccessTo T F pal cube)
    (hpal : ∀ {n f}, f ∈ pal n → ∀ l, l.length = n → f l ∈ coeffField F)
    (half : uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal)
      frameZero_ones) :
    ∃ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K),
      Function.Surjective grp ∧ frame.matrices = frameZero F pal :=
  exists_frame_frameZero F pal half
    (chart_frameZero_to T notHard F pal half
      (balancedAccessTo_frameActual_of_atoms T F pal cube access hpal))

end Frame

end SymPlGH.Hardness.Sorted.Cycles.NoMirror
