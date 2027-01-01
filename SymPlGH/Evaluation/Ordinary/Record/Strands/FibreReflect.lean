module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreRoute

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fibre families of reflected atoms

See Lemmas 17.27 and 17.24. The opened points of `κ^m` are joined in pairs by the cup
`Σ_j p_j ⊗ p_j` (`cupK_exists`: the sum of all points by the adjoints of the counits, then the copy of each point by
a reindexing). A generated map with code legs decomposing at the opened points with the family `Ψ_j` has a
reflected copy with code legs on its output: its adjoint with the legs bent back by the cup. It decomposes with the
adjoint family `Ψ_jᴴ` (`legDecomp_reflect`). The adjoint of a map with legs acts on a joined vector `J(η ⊗ p_j)` by
`Ψ_jᴴ` (`adjoint_legs_mulVec`), by the orthonormality of the opened points and the unitarity of `J`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
open SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker BigOperators Matrix

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ} {C : CodeFibre Φ D} {O : CodeOps F}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The sum of all opened points of `κ^m`** from the empty word. -/
theorem sumK_exists (hO : OpsLiteral C O) : ∀ m : ℕ,
    ∃ (S : Mat F.dim (.empty : Word (Option ι)) (kWord (ι := ι) m)) (hS : RReal S), ∀ x : J₀,
      Φ.map ⟨S, hS.mem⟩ x x *ᵥ ptW C .empty x () = ∑ j, ptW C (kWord m) x j
  | 0 => ⟨(1 : Mat F.dim (.empty : Word (Option ι)) .empty), RReal.one _, fun x => by
      erw [Φ.map_one, Matrix.one_mulVec, Fintype.sum_unique]; rfl⟩
  | m + 1 => by
    obtain ⟨S, hS, hSact⟩ := sumK_exists hO m
    obtain ⟨E, hE, hEact⟩ := ext_sum (C := C) (ι := ι) hO m
    refine ⟨E * S, hS.comp hE, fun x => ?_⟩
    rw [map_mul_mulVec hS.mem hE.mem (hS.comp hE).mem, hSact, Matrix.mulVec_sum]
    simp only [hEact]
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun p : Fin D × PIdx D (kWord (ι := ι) m) =>
      ptW C (kWord (m + 1)) x (p : PIdx D (kWord (ι := ι) (m + 1))))).symm

/-- **The copy of the points of `κ^m`**: each point to the pair of two copies of it. -/
theorem ptR_diag (hO : OpsLiteral C O) (m : ℕ) :
    PtR C (X := kWord (ι := ι) m) (Y := .tensor (kWord m) (kWord m)) (fun j => (j, j)) := by
  refine ((ptR_reindex hO (m + m) m (appendR (id : Fin m → Fin m) id)).comp (ptR_split m m)).congr ?_
  funext j
  simp only [Function.comp]
  rw [show kIdx ι D m j ∘ appendR (id : Fin m → Fin m) id = appendR (kIdx ι D m j) (kIdx ι D m j) by
    rw [← appendR_comp]; rfl, splitIdx_appendR, Equiv.symm_apply_apply]

/-- **The cup of the opened points of `κ^m`**: `Σ_j p_j ⊗ p_j` from the empty word. -/
theorem cupK_exists (hO : OpsLiteral C O) (m : ℕ) :
    ∃ (U : Mat F.dim (.empty : Word (Option ι)) (.tensor (kWord (ι := ι) m) (kWord m))) (hU : RReal U),
      ∀ x : J₀, Φ.map ⟨U, hU.mem⟩ x x *ᵥ ptW C .empty x () =
        ∑ j, Φ.J (kWord m) (kWord m) x x *ᵥ relTensorVec (I₁ := fun b => Φ.Idx (kWord (ι := ι) m) x b)
          (I₂ := fun b => Φ.Idx (kWord (ι := ι) m) b x) x (ptW C (kWord m) x j) (ptW C (kWord m) x j) := by
  obtain ⟨S, hS, hSact⟩ := sumK_exists hO m
  obtain ⟨Dg, hDg, hDact⟩ := ptR_diag (C := C) hO m
  refine ⟨Dg * S, hS.comp hDg, fun x => ?_⟩
  rw [map_mul_mulVec hS.mem hDg.mem (hS.comp hDg).mem, hSact, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => hDact x j

/-- **The adjoint of a map with legs on a joined vector**: `J(η ⊗ p_j) ↦ Ψ_jᴴ η`. -/
theorem adjoint_legs_mulVec {X Y : Word (Option ι)} {m : ℕ} {G : Mat F.dim X (.tensor Y (kWord m))}
    (hG : G ∈ F.homSpan _ _) {Ψ : PIdx D (kWord (ι := ι) m) → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ}
    (hdec : LegDecomp C G hG Ψ) (a c : J₀) (j : PIdx D (kWord (ι := ι) m)) (η : Φ.Idx Y a c → ℂ) :
    Φ.map ⟨Gᴴ, F.adjoint_mem hG⟩ a c *ᵥ
      (Φ.J Y (kWord m) a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx Y a b) (I₂ := fun b => Φ.Idx (kWord (ι := ι) m) b c)
        c η (ptW C (kWord m) c j)) = (Ψ j a c)ᴴ *ᵥ η := by
  rw [Φ.map_adjoint ⟨G, hG⟩ a c]
  funext i
  have hcol := hdec a c (Pi.single i 1)
  have e1 : ((Φ.map ⟨G, hG⟩ a c)ᴴ *ᵥ (Φ.J Y (kWord m) a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx Y a b)
      (I₂ := fun b => Φ.Idx (kWord (ι := ι) m) b c) c η (ptW C (kWord m) c j))) i =
      ∑ k, star ((Φ.map ⟨G, hG⟩ a c *ᵥ Pi.single i 1) k) *
        (Φ.J Y (kWord m) a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx Y a b)
          (I₂ := fun b => Φ.Idx (kWord (ι := ι) m) b c) c η (ptW C (kWord m) c j)) k := by
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply]
  rw [e1, hcol]
  have h2 : ∀ k, star ((∑ l, Φ.J Y (kWord m) a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx Y a b)
      (I₂ := fun b => Φ.Idx (kWord (ι := ι) m) b c) c (Ψ l a c *ᵥ Pi.single i 1) (ptW C (kWord m) c l)) k) =
      ∑ l, star ((Φ.J Y (kWord m) a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx Y a b)
      (I₂ := fun b => Φ.Idx (kWord (ι := ι) m) b c) c (Ψ l a c *ᵥ Pi.single i 1) (ptW C (kWord m) c l)) k) := by
    intro k; rw [Finset.sum_apply, star_sum]
  simp_rw [h2, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e2 : ∀ l : PIdx D (kWord (ι := ι) m), ∑ k, star ((Φ.J Y (kWord m) a c *ᵥ
      relTensorVec (I₁ := fun b => Φ.Idx Y a b) (I₂ := fun b => Φ.Idx (kWord (ι := ι) m) b c) c
        (Ψ l a c *ᵥ Pi.single i 1) (ptW C (kWord m) c l)) k) *
      (Φ.J Y (kWord m) a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx Y a b)
        (I₂ := fun b => Φ.Idx (kWord (ι := ι) m) b c) c η (ptW C (kWord m) c j)) k =
      (∑ k, star ((Ψ l a c *ᵥ Pi.single i 1) k) * η k) * (if l = j then 1 else 0) := by
    intro l
    rw [J_inner, relTensorVec_inner, ptW_kWord_orthonormal]
  simp_rw [e2]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply]


/-- **The reflected copy of a map with code legs**: its adjoint with the legs bent back to the output by the cup
of the opened points; it decomposes with the adjoint family. -/
theorem legDecomp_reflect (hO : OpsLiteral C O) {X Y : Word (Option ι)} {m : ℕ}
    {G : Mat F.dim X (.tensor Y (kWord m))} (hG : RReal G)
    {Ψ : PIdx D (kWord (ι := ι) m) → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ}
    (hdec : LegDecomp C G hG.mem Ψ) :
    ∃ (G' : Mat F.dim Y (.tensor X (kWord m))) (hG' : RReal G'),
      LegDecomp C G' hG'.mem (fun j a c => (Ψ j a c)ᴴ) := by
  obtain ⟨U, hU, hUact⟩ := cupK_exists (C := C) hO m
  have h₁ : RReal (ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit).symm : Mat F.dim Y (.tensor Y .empty)) :=
    (RReal.of_diagram (F := F) (.adjoint (.unitR Y))).congr (ofEquiv_adj _)
  have h₂ := (RReal.one (F := F) Y).kron hU
  have h₃ := rreal_assoc_symm (F := F) Y (kWord (ι := ι) m) (kWord m)
  have h₄ := hG.adj.kron (RReal.one (F := F) (kWord (ι := ι) m))
  refine ⟨_, h₁.comp (h₂.comp (h₃.comp h₄)) |>.congr rfl, ?_⟩
  intro a c η
  rw [map_mul_mulVec h₁.mem (h₂.comp (h₃.comp h₄)).mem, unitR_symm_mulVec,
    map_mul_mulVec h₂.mem (h₃.comp h₄).mem]
  erw [one_kron_mulVec (Φ := Φ) ⟨U, hU.mem⟩ a c c η (Pi.single (Φ.unitPt c) 1)]
  erw [hUact c]
  rw [relTensorVec_sum_right', Matrix.mulVec_sum, map_mul_mulVec h₃.mem h₄.mem, Matrix.mulVec_sum,
    Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [assoc_symm_mulVec]
  erw [kron_one_mulVec (Φ := Φ) ⟨Gᴴ, hG.adj.mem⟩ a c c]
  rw [adjoint_legs_mulVec hG.mem hdec a c j η]

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
