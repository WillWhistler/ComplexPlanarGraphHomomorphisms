module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumCompare
public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumPairCompare
public import SymPlGH.Even.Direct.ClassVariants
public import SymPlGH.Evaluation.Odd.Structure.ShorePairMirror
public import SymPlGH.Evaluation.Odd.Fine.PairCableProjection
public import SymPlGH.Evaluation.Odd.Fine.CornerCarrier

@[expose] public section

attribute [local simp] Function.swap

/-!
# Two placed exchanges of a fine strand agree on its total-zero pair and on its vacuum (Section 15)

Lemma 15.16, at `Y` the fine strand
itself, with the words `D D` (the total-zero pair `P_DD`) and `P_0 D` (the vacuum).

* `exchange_rowSum`, `exchange_blocks`, `exchange_flip`: a placed exchange has checkerboard block projections and passes
  the vector of ones of the passed strand literally;
* `FineCodeData.exchange_pairAgree`: **two placed exchanges of a fine strand through itself, at its site and chart, have
  equal cuts `(1 ⊗ P_DD) c (P_DD ⊗ 1)` of their cables over the pair** (`cornerPairMat`);
* `FineCodeData.exchange_vacAgree`: **and equal cuts `(1 ⊗ P_0) g (P_0 ⊗ 1)` by the vacuum** (`cornerOneMat`);
* `cornerPairMat_map_star`, `cornerOneMat_map_star`: the cuts commute with complex conjugation.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors MarkedRectangularOperator
open scoped Kronecker

/-- A natural map of carriers along an equality of matrices. -/
theorem carrierHom_of_eq {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y Z : Type} [Fintype Y]
    [DecidableEq Y] [Fintype Z] [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Z} {f g : Matrix Z Y ℂ}
    (h : CodeFamily.Carrier.Hom P Q f) (e : f = g) : CodeFamily.Carrier.Hom P Q g :=
  e ▸ h

section Exchange

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The blocks of a passage with the probe units sum to one over the inputs. -/
theorem exchange_rowSum {C : Matrix (B × A) (A × B) ℂ} (h : ProbeExchangeUnits C) (a : A) :
    ∑ x, passageBlock C a x = 1 := by
  ext y z
  simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
  exact h.first y a z

/-- A passage with the probe units passes the vector of ones of the passed carrier literally. -/
theorem exchange_flip {C : Matrix (B × A) (A × B) ℂ} (h : ProbeExchangeUnits C) (v : A → ℂ) :
    C *ᵥ vtens v (fun _ => (1 : ℂ)) = vtens (fun _ => (1 : ℂ)) v := by
  funext ⟨u, w⟩
  simp only [Matrix.mulVec, dotProduct, vtens, mul_one, one_mul, Fintype.sum_prod_type]
  have e : ∀ a, (∑ b, C (u, w) (a, b) * v a) = (if w = a then 1 else 0) * v a := by
    intro a
    rw [← Finset.sum_mul, h.second u w a]
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The conjugate of a cut cable over the pair is the cut cable of the conjugates. -/
theorem cornerPairMat_map_star (g : Matrix (B × A) (A × B) ℂ) (Q : Matrix (A × A) (A × A) ℂ) :
    (cornerPairMat g Q).map star = cornerPairMat (g.map star) (Q.map star) := by
  simp only [cornerPairMat, starMap_mul, kron_map_star, one_map_star, pairCableMat_map_star]

/-- The conjugate of a cut passage is the cut passage of the conjugates. -/
theorem cornerOneMat_map_star (g : Matrix (B × A) (A × B) ℂ) (W : Matrix A A ℂ) :
    (cornerOneMat g W).map star = cornerOneMat (g.map star) (W.map star) := by
  simp only [cornerOneMat, starMap_mul, kron_map_star, one_map_star]

end Exchange

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-- A placed exchange has checkerboard block projections. -/
theorem exchange_blocks {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {J : Matrix (Fin a → Fin q ⊕ Fin q) A ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) B ℂ}
    (E : NativeProbeExchange X.palette X.presentation.field.complexEmbedding u v J K) :
    CheckerboardBlockProjections E.exchange :=
  checkerboardBlockProjections_of_copyNatural E.exchange E.iso E.coiso E.copyLeft (exchange_rowSum E.units)

/-- Appending two zero port currents gives the zero current. -/
theorem append_zero_current :
    Fin.append (0 : Fin 1 → X.palette.PortCurrent) (0 : Fin 1 → X.palette.PortCurrent) = 0 := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

namespace FineCodeData

variable (d : FineCodeData X CR CL) (i : Bool) [Nonempty (FineProbeLabel S T i)]

/-- A placed exchange of a fine strand is a scaled bank member. -/
theorem exchange_scaledMem {u : Fin 1 → Bool} {J : Matrix (Fin 1 → Fin q ⊕ Fin q) (FineProbeLabel S T i) ℂ}
    (hu : u = fun _ : Fin 1 => d.F.shore i) (hJ : J = d.F.chart i)
    (E : NativeProbeExchange X.palette X.presentation.field.complexEmbedding u u J J) :
    E.exchange ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) (fun _ : Fin 1 => d.F.shore i))
      (Fin.append (fun _ : Fin 1 => d.F.shore i) (fun _ : Fin 1 => d.F.shore i))
      (Fin.append (0 : Fin 1 → X.palette.PortCurrent) 0) (Fin.append (0 : Fin 1 → X.palette.PortCurrent) 0)
      (orderedProductChart (d.F.chart i) (d.F.chart i)) (orderedProductChart (d.F.chart i) (d.F.chart i)) := by
  subst hu hJ
  rw [append_zero_current]
  exact ResiduePalette.scaledMem_of_mem (SymPlGH.Record.Direct.exchange_mem E)

/-- **Two placed exchanges of a fine strand through itself have equal cuts of their cables over the pair by the
total-zero pair** (Lemma 15.16 at the word `D D`, `pairAgree_of_scaled`). -/
theorem exchange_pairAgree {u u' : Fin 1 → Bool} {J J' : Matrix (Fin 1 → Fin q ⊕ Fin q) (FineProbeLabel S T i) ℂ}
    (hu : u = fun _ : Fin 1 => d.F.shore i) (hJ : J = d.F.chart i)
    (hu' : u' = fun _ : Fin 1 => d.F.shore i) (hJ' : J' = d.F.chart i)
    (E : NativeProbeExchange X.palette X.presentation.field.complexEmbedding u u J J)
    (E' : NativeProbeExchange X.palette X.presentation.field.complexEmbedding u' u' J' J') :
    cornerPairMat E.exchange (d.totalZeroPair i) = cornerPairMat E'.exchange (d.totalZeroPair i) := by
  have hn : (fun _ : FineProbeLabel S T i => (1 : ℂ)) ≠ 0 := by
    intro h
    obtain ⟨x⟩ := ‹Nonempty (FineProbeLabel S T i)›
    exact one_ne_zero (congrFun h x)
  have h := d.pairAgree_of_scaled i (K := ⟨FineProbeLabel S T i⟩) (matPassage E.exchange ⟨E.iso, E.coiso⟩)
    (matPassage E'.exchange ⟨E'.iso, E'.coiso⟩) (exchange_blocks E) (exchange_blocks E')
    (w := fun _ : Fin 1 => d.F.shore i) (c := 0) (Hc := d.F.chart i) (d.F.isometry i) (d.F.wire i)
    (d.exchange_scaledMem i hu hJ E) (d.exchange_scaledMem i hu' hJ' E') hn (exchange_flip E.units)
    (exchange_flip E'.units)
  have h' := d.pairAgree_compress i h
  simp only [cornerPairMat, pairCableMat_eq]
  exact h'

/-- **Two placed exchanges of a fine strand through itself have equal cuts by the vacuum** (Lemma 15.16 at the word
`P_0 D`, `vacuumAgree_of_scaled`). -/
theorem exchange_vacAgree {u u' : Fin 1 → Bool} {J J' : Matrix (Fin 1 → Fin q ⊕ Fin q) (FineProbeLabel S T i) ℂ}
    (hu : u = fun _ : Fin 1 => d.F.shore i) (hJ : J = d.F.chart i)
    (hu' : u' = fun _ : Fin 1 => d.F.shore i) (hJ' : J' = d.F.chart i)
    (E : NativeProbeExchange X.palette X.presentation.field.complexEmbedding u u J J)
    (E' : NativeProbeExchange X.palette X.presentation.field.complexEmbedding u' u' J' J') :
    cornerOneMat E.exchange (d.vacuumProj i) = cornerOneMat E'.exchange (d.vacuumProj i) := by
  have hn : (fun _ : FineProbeLabel S T i => (1 : ℂ)) ≠ 0 := by
    intro h
    obtain ⟨x⟩ := ‹Nonempty (FineProbeLabel S T i)›
    exact one_ne_zero (congrFun h x)
  have h := d.vacuumAgree_of_scaled i (K := ⟨FineProbeLabel S T i⟩) (matPassage E.exchange ⟨E.iso, E.coiso⟩)
    (matPassage E'.exchange ⟨E'.iso, E'.coiso⟩) (exchange_blocks E) (exchange_blocks E')
    (w := fun _ : Fin 1 => d.F.shore i) (c := 0) (Hc := d.F.chart i) (d.F.isometry i) (d.F.wire i)
    (d.exchange_scaledMem i hu hJ E) (d.exchange_scaledMem i hu' hJ' E') hn (exchange_flip E.units)
    (exchange_flip E'.units)
  have h' := d.vacuumAgree_compress i h
  simp only [cornerOneMat]
  exact h'

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
