module

public import SymPlGH.Evaluation.Odd.Record.VacuaCrossOfTwists
public import SymPlGH.Evaluation.Odd.Record.RecordChainRealize
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHostNatural

/-!
# Naturality of a cable from realizations, and through the passages read on two letters (Lemmas 15.16 and 15.17)

Lemma 15.17 (the passage through a letter read on two letters is the transported cable of the
two passages; Lemma 15.17), Lemmas 13.19 and 15.16.

* `cabNat_of_realized`: when the cables through two words and the map beside the passing word on both sides are
  realizations along a column chain in matching coordinates, naturality of the cable for the map is the equation of
  the realized matrices.
* `cabNat_cab`: the cable of two natural passages is natural; `cabNat_passAlong`: a passage transported along a map of
  letters natural for the cable is natural; `cabNat_of_fused`: the map of letters reading a letter on two letters is
  natural for a cable whose passage through the letter is the transported cable of the two.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cab)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} {laws : Rr.Laws}

section Words

variable {h : WordCat laws} {E : h ⟶ h} {p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h}

/-- Transports between equal words are natural for the cable. -/
theorem cabNat_eqToHom {x y : List (Fin Rr.letters)} (hxy : x = y) :
    CabNat E p (eqToHom (congrArg (WordCat.mk (laws := laws)) hxy)) := by
  subst hxy
  exact cabNat_id x

/-- **The cable of two natural passages is natural.** -/
theorem cabNat_cab (hE : E ≫ E = E) (hp : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c)
    {a : List (Fin Rr.letters)} {x y : Fin Rr.letters}
    {Rx : (⟨a⟩ : WordCat laws) ⊗ ⟨[x]⟩ ⟶ (⟨[x]⟩ : WordCat laws) ⊗ ⟨a⟩}
    {Ry : (⟨a⟩ : WordCat laws) ⊗ ⟨[y]⟩ ⟶ (⟨[y]⟩ : WordCat laws) ⊗ ⟨a⟩}
    (nx : CabNat (x := a ++ [x]) (y := [x] ++ a) E p Rx) (ny : CabNat (x := a ++ [y]) (y := [y] ++ a) E p Ry) :
    CabNat (x := a ++ ([x] ++ [y])) (y := ([x] ++ [y]) ++ a) E p (cab Rx Ry) := by
  unfold cab
  have e1 : (α_ (⟨a⟩ : WordCat laws) ⟨[x]⟩ ⟨[y]⟩).inv =
      eqToHom (congrArg (WordCat.mk (laws := laws)) (List.append_assoc a [x] [y]).symm) := rfl
  have e2 : (α_ (⟨[x]⟩ : WordCat laws) ⟨a⟩ ⟨[y]⟩).hom =
      eqToHom (congrArg (WordCat.mk (laws := laws)) (List.append_assoc [x] a [y])) := rfl
  have e3 : (α_ (⟨[x]⟩ : WordCat laws) ⟨[y]⟩ ⟨a⟩).inv =
      eqToHom (congrArg (WordCat.mk (laws := laws)) (List.append_assoc [x] [y] a).symm) := rfl
  rw [e1, e2, e3]
  refine (cabNat_eqToHom (List.append_assoc a [x] [y]).symm).comp ((CabNat.tensor (x := a ++ [x]) (y := [x] ++ a)
    (x' := [y]) (y' := [y]) hE hp nx (cabNat_id [y])).comp ((cabNat_eqToHom (List.append_assoc [x] a [y])).comp
      ((CabNat.tensor (x := [x]) (y := [x]) (x' := a ++ [y]) (y' := [y] ++ a) hE hp (cabNat_id [x]) ny).comp
        (cabNat_eqToHom (List.append_assoc [x] [y] a).symm))))

/-- **A passage transported along a map of letters natural for the cable, with its adjoint, is natural.** -/
theorem cabNat_passAlong (hE : E ≫ E = E) (hp : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c)
    {a k k' : List (Fin Rr.letters)} {P : (⟨a⟩ : WordCat laws) ⊗ ⟨k⟩ ⟶ (⟨k⟩ : WordCat laws) ⊗ ⟨a⟩}
    {Φ : (⟨k'⟩ : WordCat laws) ⟶ ⟨k⟩} (nP : CabNat (x := a ++ k) (y := k ++ a) E p P) (nΦ : CabNat E p Φ)
    (nΦa : CabNat E p ((wordDagger laws).adjoint Φ)) :
    CabNat (x := a ++ k') (y := k' ++ a) E p (passAlong (wordDagger laws) P Φ) := by
  unfold passAlong
  have l : CabNat (x := a ++ k') (y := a ++ k) E p ((⟨a⟩ : WordCat laws) ◁ Φ) := by
    rw [← MonoidalCategory.id_tensorHom]
    exact CabNat.tensor hE hp (cabNat_id a) nΦ
  have r : CabNat (x := k ++ a) (y := k' ++ a) E p ((wordDagger laws).adjoint Φ ▷ (⟨a⟩ : WordCat laws)) := by
    rw [← MonoidalCategory.tensorHom_id]
    exact CabNat.tensor hE hp nΦa (cabNat_id a)
  exact l.comp (nP.comp r)

/-- **The map of letters reading a letter on two letters is natural for a cable** whose passage through the letter is
the passage along the map of the cable of the passages through the two letters, the map being a coisometry. -/
theorem cabNat_of_fused (hpr : ∀ c, p c ≫ ((⟨[c]⟩ : WordCat laws) ◁ E) = p c) {x y c : Fin Rr.letters}
    {Φ : (⟨[c]⟩ : WordCat laws) ⟶ ⟨[x, y]⟩} (hΦ : (wordDagger laws).adjoint Φ ≫ Φ = 𝟙 _)
    (hpc : p c = passAlong (wordDagger laws) (cab (p x) (p y)) Φ) :
    CabNat E p Φ ∧ CabNat E p ((wordDagger laws).adjoint Φ) := by
  have c1 : wcable laws E p [c] = (h ◁ Φ) ≫ cab (p x) (p y) ≫ ((wordDagger laws).adjoint Φ ▷ h) := by
    rw [wcable_single c (hpr c), hpc]
    rfl
  have c2 : wcable laws E p [x, y] = cab (p x) (p y) := by
    change cab (p x) (wcable laws E p [y]) = cab (p x) (p y)
    rw [wcable_single y (hpr y)]
  constructor
  · unfold CabNat
    rw [c1, c2]
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight, hΦ, MonoidalCategory.id_whiskerRight]
    erw [Category.comp_id]
  · unfold CabNat
    rw [c1, c2, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hΦ, MonoidalCategory.whiskerLeft_id]
    erw [Category.id_comp]

end Words

section Realized

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b)) (hK : MatOverL L C.K)
  (hu : MatOverL L R.unitCol)
  {T₁ T₂ T₃ T₄ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂] [Fintype T₃] [DecidableEq T₃]
  [Fintype T₄] [DecidableEq T₄]

include hm hK hu in
/-- **Naturality of a cable for a map from realizations**: when the cables through the source and the target and the
map beside the passing word on both sides are realizations along a column chain in matching coordinates, the cable is
natural for the map as soon as the realized matrices satisfy the equation of the square. -/
theorem cabNat_of_realized {h : List (Fin Rr.letters)} {e : Rr.OMap h h} {pass : ∀ c, Rr.OMap (h ++ [c]) ([c] ++ h)}
    (he : Rr.OBimod laws e) (hp : ∀ c, Rr.OBimod laws (pass c)) {x y : List (Fin Rr.letters)} {ψ : Rr.OMap x y}
    (hψ : Rr.OBimod laws ψ)
    (e₁ : WordIdx Rr.letterDim (h ++ x) ≃ T₁) (e₂ : WordIdx Rr.letterDim (x ++ h) ≃ T₂)
    (e₃ : WordIdx Rr.letterDim (h ++ y) ≃ T₃) (e₄ : WordIdx Rr.letterDim (y ++ h) ≃ T₄)
    {Mx : Matrix (Fin k × T₂) (Fin k × T₁) ℂ} {My : Matrix (Fin k × T₄) (Fin k × T₃) ℂ}
    {A : Matrix (Fin k × T₃) (Fin k × T₁) ℂ} {B : Matrix (Fin k × T₄) (Fin k × T₂) ℂ}
    (hMx : MatOverL L Mx) (hMy : MatOverL L My) (hA : MatOverL L A) (hB : MatOverL L B)
    (lMx : LeftLin (F.compMulOf sort R.ι) Mx) (lMy : LeftLin (F.compMulOf sort R.ι) My)
    (lA : LeftLin (F.compMulOf sort R.ι) A) (lB : LeftLin (F.compMulOf sort R.ι) B)
    (hMA : MatOverL L (My * A)) (hBM : MatOverL L (B * Mx))
    (rx : letterCable laws e pass x = recordWordRealizeAtL laws C hm e₁ e₂ hK hu hMx)
    (ry : letterCable laws e pass y = recordWordRealizeAtL laws C hm e₃ e₄ hK hu hMy)
    (rA : otensor laws (oid laws h) ψ = recordWordRealizeAtL laws C hm e₁ e₃ hK hu hA)
    (rB : otensor laws ψ (oid laws h) = recordWordRealizeAtL laws C hm e₂ e₄ hK hu hB)
    (sq : My * A = B * Mx) :
    CabNat (h := (⟨h⟩ : WordCat laws)) (wordRd laws e) (fun c => wordRd laws (pass c)) (wordRd laws ψ) := by
  rw [cabNat_iff_omap he hp hψ, rx, ry, rA, rB, ocomp_recordWordRealizeAtL laws C hm e₁ e₃ e₄ hK hu lA lMy hA hMy hMA,
    ocomp_recordWordRealizeAtL laws C hm e₁ e₂ e₄ hK hu lMx lB hMx hB hBM]
  have key : ∀ (f g : Matrix (Fin k × T₄) (Fin k × T₁) ℂ) (hf : MatOverL L f) (hg : MatOverL L g), f = g →
      recordWordRealizeAtL laws C hm e₁ e₄ hK hu hf = recordWordRealizeAtL laws C hm e₁ e₄ hK hu hg := by
    intro f g hf hg hfg
    subst hfg
    rfl
  exact key _ _ _ _ sq

end Realized

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
