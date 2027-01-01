module

public import SymPlGH.Paper.Standalone.CSPHard.Access

/-!
# Atom access for the planar #CSP

Theorem 27.1 and Lemma 21.2. The plane
Holant problem of `Pl-#CSP(atoms)` has atom access to itself: every finite
palette whose left signatures are atoms, conjugate mirrors of atoms, the
ternary equality or the zero binary, and whose right signatures are the
identity binary, reduces to it.

The atoms and `eq3` are labels of `cspPalette atoms`, and a conjugate mirror
of an atom is an atom since the set is closed under conjugate reflection.
The identity binary is realized on the left as a ternary equality capped
by the unary all-ones (a ternary equality with two legs joined), and the
zero binary then follows by product interpolation along the identity
(every product of the identity on its support is `1`, every product of the
zero binary of the same length is `0`). A signature is determined by its
complex tensor on the cube, so each signature of the palette is a label of
the extended palette, and the sub-palette reduction finishes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone.CSPHard

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.ProductCompatibility
open PlanarHom.Boolean (Cube)
open scoped ComplexConjugate

variable {e d : ℕ}

/-- The tensor of a signature, read on the cube colours of an assignment. -/
theorem signatureTensor_ofFn {K : Type} [Field K] (emb : K →+* ℂ) (cube : Fin d ≃ Cube e)
    (σ : SymPlGH.Statement.Signature K d) (a : Fin σ.arity → Fin d) :
    signatureTensor emb cube σ (List.ofFn fun i => cube (a i)) = emb (σ.table a) := by
  unfold signatureTensor
  split
  · congr 2
    funext i
    simp
  · simp_all

/-- A signature is determined by its arity and its complex tensor on the cube. -/
theorem signature_eq_of_signatureTensor {K : Type} [Field K] (emb : K →+* ℂ) (cube : Fin d ≃ Cube e)
    {σ τ : SymPlGH.Statement.Signature K d} (h : σ.arity = τ.arity)
    (ht : ∀ l : List (Cube e), l.length = σ.arity →
      signatureTensor emb cube σ l = signatureTensor emb cube τ l) : σ = τ := by
  obtain ⟨n, s⟩ := σ
  obtain ⟨m, t⟩ := τ
  dsimp only at h
  subst h
  congr
  funext a
  apply emb.injective
  have key := ht (List.ofFn fun i => cube (a i)) (by simp)
  have hs := signatureTensor_ofFn emb cube ⟨n, s⟩ a
  have ht' := signatureTensor_ofFn emb cube ⟨n, t⟩ a
  exact hs.symm.trans (key.trans ht')

/-- The ternary equality on the colours reads as `eq3` on the cube. -/
theorem signatureTensor_eqSig (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (l : List (Cube e)) (hl : l.length = 3) :
    signatureTensor F.complexEmbedding cube (eqSig F.K d) l = eq3 l := by
  match l, hl with
  | [x, y, z], _ =>
    unfold signatureTensor eq3
    split
    swap
    · simp_all [eqSig]
    simp only [eqSig]
    have h01 : (cube.symm x = cube.symm y) ↔ x = y := cube.symm.apply_eq_iff_eq
    have h12 : (cube.symm y = cube.symm z) ↔ y = z := cube.symm.apply_eq_iff_eq
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero,
      List.getElem_cons_succ, List.getD_cons_zero, List.getD_cons_succ, h01, h12]
    split_ifs <;> simp

/-- The zero binary reads as the zero tensor on the cube. -/
theorem signatureTensor_zero (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (l : List (Cube e)) :
    signatureTensor F.complexEmbedding cube (binaryOfColours (0 : Fin d → Fin d → F.K)) l = 0 := by
  unfold signatureTensor
  split_ifs <;> simp [binaryOfColours]

/-- A left signature of the palette with the given tensor is a left label for it. -/
private theorem leftHas_of_mem {K : Type} [Field K] {cube : Fin d ≃ Cube e} {emb : K →+* ℂ}
    {palette : Palette K d} {n : ℕ} {f : Cycles.Tensor e} {σ : SymPlGH.Statement.Signature K d}
    (hσ : σ ∈ palette.left) (h : σ.arity = n)
    (ht : ∀ a : Fin n → Fin d, emb (σ.table (a ∘ Fin.cast h)) = toB cube n f a) :
    LeftHas cube emb palette n f := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hσ
  exact ⟨i, h, ht⟩

/-- The identity binary on the colours. -/
def idTable (K : Type) [Field K] (d : ℕ) : Fin d → Fin d → K := fun x y => if x = y then 1 else 0

/-- The identity binary is realized over the palette of `Pl-#CSP(atoms)`: a
ternary equality with its last leg capped by a ternary equality whose two
other legs are joined. -/
theorem idTable_realized (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) :
    ∃ f : Cycles.Tensor e, Realized cube F.complexEmbedding (cspPalette atoms) 2 f ∧
      ∀ a, F.complexEmbedding ((binaryOfColours (idTable F.K d)).table a) = toB cube 2 f a := by
  let I : IdentityRight (cspPalette atoms) :=
    { index := ⟨0, by simp [paletteSide, cspPalette]⟩
      arity := rfl
      table := fun _ => rfl }
  have hE : Realized cube F.complexEmbedding (cspPalette atoms) 3 eq3 := by
    refine .of_leftHas (leftHas_of_mem (σ := eqSig F.K d) (by simp [cspPalette]) rfl fun a => ?_)
    exact (signatureTensor_ofFn F.complexEmbedding cube (eqSig F.K d) a).symm.trans
      (signatureTensor_eqSig F cube _ (by simp [eqSig]))
  have hU := hE.contract (m := 0) (k := 1) I
  have hId := (hE.juxt hU).contract (m := 2) (k := 0) I
  refine ⟨_, hId, fun a : Fin 2 → Fin d => ?_⟩
  have hsum : ∀ z : Cube e, (∑ w : Cube e, eq3 ([] ++ w :: w :: [z])) = 1 := by
    intro z
    simp [eq3]
  simp only [toB, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, List.take, List.drop,
    List.nil_append, List.cons_append]
  simp only [binaryOfColours, idTable, eq3, List.getD_cons_zero, List.getD_cons_succ]
  have hc : (cube (a 0) = cube (a 1)) ↔ a 0 = a 1 := cube.apply_eq_iff_eq
  by_cases h : a 0 = a 1
  · simp [h]
  · simp [h, hc]

/-- **Atom access for the planar #CSP** (Theorem 27.1).
For a finite signature set on `𝔽₂ᵉ` over an exact field, closed under
conjugate reflection, every finite palette whose left signatures are atoms,
their conjugate mirrors, the ternary equality or the zero binary, with the
identity binary on the right, reduces to `Pl-#CSP(atoms)`. -/
theorem csp_atom_access (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) (mirror : MirrorClosed F cube atoms) :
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
    rcases hf with hf | ⟨f₀, h₀, rfl⟩ | ⟨har, rfl⟩ | ⟨har, rfl⟩
    · exact Or.inl (atom hf hread)
    · exact Or.inl (atom (mirror h₀) hread)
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

end SymPlGH.Paper.Standalone.CSPHard
