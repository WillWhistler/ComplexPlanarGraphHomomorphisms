module

public import SymPlGH.Decision.Spaces.Graded.TransportNamed
public import SymPlGH.Decision.Spaces.Graded.GStrand

/-!
# Presented objects carried along a word functor

Section 43 (a range is given by an isometry `j` into a sum of words) and Section 44. A presented object
whose object is named is carried along the word functor (`PObj.mapW`): the same summands and weights, the presenting
maps carried. The summands of a presented object of the target are carried summands of a presented
object of the source (`PCorr`, in any word categories) when they are those of the source, up to a bijection, on the same
words, with the carried presenting maps; the presented object corresponds to the source one (`PObj.Corr`, extending
`PCorr`) when moreover the weights agree. Membership of maps between presented objects is carried
along correspondences (`PObj.Mem.corr`). The carried objects, the words, the tensor products and the presentations
through unitaries correspond. Over a larger family of generators a presented object is presented with the same data
(`PObj.mono`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile.Bal SymPlGH.Tensor.Symmetry PObj

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}

/-! ### Membership along identified words -/

/-- Membership in a word category is kept along identifications of the words. -/
theorem WordCat.mem_eqToHom {τ : Type} {L : τ → C} {T : WordCat L d} {P P' Q Q' : Word τ} (hP : P' = P)
    (hQ : Q' = Q) {g : real L P ⟶ real L Q} (hg : g ∈ T.S P Q) :
    eqToHom (congrArg (real L) hP) ≫ g ≫ eqToHom (congrArg (real L) hQ).symm ∈ T.S P' Q' := by
  subst hP hQ
  simpa using hg

/-! ### Larger families of generators -/

section Mono

variable {G₁ G₂ : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **A presented object over a larger family of generators**, with the same data. -/
@[reducible] def PObj.mono (hG : ∀ X Y, G₁ X Y ⊆ G₂ X Y) (A : PObj (genWordCat d G₁)) : PObj (genWordCat d G₂) where
  X := A.X
  ι := A.ι
  fin := A.fin
  P := A.P
  j := A.j
  w := A.w
  w_pos := A.w_pos
  iso := A.iso
  proj i k := mem_genWordCat_mono hG (A.proj i k)

/-- A presentation over a larger family of generators, with the same data. -/
@[reducible] def Pres.mono (hG : ∀ X Y, G₁ X Y ⊆ G₂ X Y) {X : C} (p : Pres (genWordCat d G₁) X) :
    Pres (genWordCat d G₂) X where
  ι := p.ι
  fin := p.fin
  P := p.P
  j := p.j
  w := p.w
  w_pos := p.w_pos
  iso := p.iso
  proj i k := mem_genWordCat_mono hG (p.proj i k)

/-- **Membership is kept over a larger family of generators.** -/
theorem PObj.Mem.mono (hG : ∀ X Y, G₁ X Y ⊆ G₂ X Y) {A B : PObj (genWordCat d G₁)} {f : A.X ⟶ B.X}
    (hf : Mem A B f) : Mem (A.mono hG) (B.mono hG) f :=
  fun i k => mem_genWordCat_mono hG (hf i k)

end Mono

/-! ### Carried presented objects -/

section Carry

variable (Ψ : WordFunctor d d' V W) (ix : Λ ⊕ κ → Nm) (hV : ∀ x, V (ix x) = gl R D x)
  (hW : ∀ x, W (ix x) = gl R' D' x) {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **A presented object carried along the word functor**, at a named partner of its object: the same summands and
weights, the presenting maps carried. -/
@[reducible] def PObj.mapW (A : PObj (genWordCat d G)) {X' : C'} (a : NPair V W A.X X') :
    PObj (genWordCat d' (mapGens Ψ ix hV hW G)) where
  X := X'
  ι := A.ι
  fin := A.fin
  P := A.P
  j i := tm Ψ a (NPair.word V W ix hV hW (A.P i)) (A.j i)
  w := A.w
  w_pos := A.w_pos
  iso := by
    have e : ∑ i, (A.w i : ℂ) • (tm Ψ a (NPair.word V W ix hV hW (A.P i)) (A.j i) ≫
        d'.adjoint (tm Ψ a (NPair.word V W ix hV hW (A.P i)) (A.j i))) =
        tm Ψ a a (∑ i, (A.w i : ℂ) • (A.j i ≫ d.adjoint (A.j i))) := by
      rw [tm_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tm_smul, tm_comp _ (NPair.word V W ix hV hW (A.P i)), tm_adjoint]
    rw [e, A.iso, tm_id]
  proj i k := by
    rw [← tm_adjoint, ← tm_comp, tm_word]
    exact mem_mapA _ _ _ _ (A.proj i k)

/-- A presentation carried along the word functor, at a named partner of its object. -/
@[reducible] def Pres.mapW {X : C} (p : Pres (genWordCat d G) X) {X' : C'} (a : NPair V W X X') :
    Pres (genWordCat d' (mapGens Ψ ix hV hW G)) X' :=
  (p.obj.mapW Ψ ix hV hW a).pres

variable {Ψ ix hV hW}

/-- **Membership is carried** along carried presented objects. -/
theorem PObj.Mem.mapW {A B : PObj (genWordCat d G)} {f : A.X ⟶ B.X} (hf : Mem A B f) {X' Y' : C'}
    (a : NPair V W A.X X') (b : NPair V W B.X Y') :
    Mem (A.mapW Ψ ix hV hW a) (B.mapW Ψ ix hV hW b) (tm Ψ a b f) := fun i k => by
  show d'.adjoint (tm Ψ a (NPair.word V W ix hV hW (A.P i)) (A.j i)) ≫ tm Ψ a b f ≫
    tm Ψ b (NPair.word V W ix hV hW (B.P k)) (B.j k) ∈ _
  rw [← tm_adjoint, ← tm_comp, ← tm_comp, tm_word]
  exact mem_mapA _ _ _ _ (hf i k)

end Carry

/-! ### Correspondences of presented objects -/

section Corr

variable {Ψ : WordFunctor d d' V W} {ix : Λ ⊕ κ → Nm} {hV : ∀ x, V (ix x) = gl R D x}
  {hW : ∀ x, W (ix x) = gl R' D' x} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

variable (Ψ ix hV hW) in
/-- **The summands of a presented object of the target are carried summands of a presented object of the source**,
in any word categories: its object is the partner of the source object under a name, and its summands are those of
the source up to a bijection, on the same words, their presenting maps carried. -/
structure PCorr {T' : WordCat (gl R' D') d'} {T : WordCat (gl R D) d} (A' : PObj T') (A : PObj T)
    (n : NPair V W A.X A'.X) where
  e : A'.ι ≃ A.ι
  hP : ∀ i, A'.P i = A.P (e i)
  hj : ∀ i, A'.j i ≫ eqToHom (congrArg (real (gl R' D')) (hP i)) =
    tm Ψ n (NPair.word V W ix hV hW (A.P (e i))) (A.j (e i))

variable (Ψ ix hV hW) in
/-- **A presented object of the target corresponding to one of the source** along the word functor: its summands are
carried summands of the source object (`PCorr`), with the same weights. -/
structure PObj.Corr (A' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))) (A : PObj (genWordCat d G))
    (n : NPair V W A.X A'.X) extends PCorr Ψ ix hV hW A' A n where
  hw : ∀ i, A'.w i = A.w (e i)

/-- **Membership is carried along correspondences.** -/
theorem PObj.Mem.corr {A B : PObj (genWordCat d G)} {A' B' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))}
    {a : NPair V W A.X A'.X} {b : NPair V W B.X B'.X} (cA : A'.Corr Ψ ix hV hW A a) (cB : B'.Corr Ψ ix hV hW B b)
    {f : A.X ⟶ B.X} (hf : Mem A B f) : Mem A' B' (tm Ψ a b f) := fun i k => by
  have hA : A'.j i = tm Ψ a (NPair.word V W ix hV hW (A.P (cA.e i))) (A.j (cA.e i)) ≫
      eqToHom (congrArg (real (gl R' D')) (cA.hP i)).symm := by
    rw [← cA.hj i]; simp
  have hB : B'.j k = tm Ψ b (NPair.word V W ix hV hW (B.P (cB.e k))) (B.j (cB.e k)) ≫
      eqToHom (congrArg (real (gl R' D')) (cB.hP k)).symm := by
    rw [← cB.hj k]; simp
  have e : d'.adjoint (A'.j i) ≫ tm Ψ a b f ≫ B'.j k =
      eqToHom (congrArg (real (gl R' D')) (cA.hP i)) ≫
        tm Ψ (NPair.word V W ix hV hW (A.P (cA.e i))) (NPair.word V W ix hV hW (B.P (cB.e k)))
          (d.adjoint (A.j (cA.e i)) ≫ f ≫ B.j (cB.e k)) ≫
        eqToHom (congrArg (real (gl R' D')) (cB.hP k)).symm := by
    rw [hA, hB, tm_comp _ a, tm_comp _ b, tm_adjoint, d'.adjoint_comp, adjoint_eqToHom]
    simp only [Category.assoc]
  rw [e, tm_word]
  exact WordCat.mem_eqToHom (cA.hP i) (cB.hP k) (mem_mapA _ _ _ _ (hf (cA.e i) (cB.e k)))

variable (Ψ ix hV hW) in
/-- A carried presented object corresponds to its source. -/
def PObj.Corr.mapW (A : PObj (genWordCat d G)) {X' : C'} (a : NPair V W A.X X') :
    (A.mapW Ψ ix hV hW a).Corr Ψ ix hV hW A a where
  e := Equiv.refl _
  hP _ := rfl
  hj _ := by simp
  hw _ := rfl

/-- A word corresponds to itself. -/
def PObj.Corr.ofWord (P : Word (Λ ⊕ κ)) :
    (PObj.ofWord (genWordCat d' (mapGens Ψ ix hV hW G)) P).Corr Ψ ix hV hW (PObj.ofWord (genWordCat d G) P)
      (NPair.word V W ix hV hW P) where
  e := Equiv.refl _
  hP _ := rfl
  hj _ := by simp
  hw _ := rfl

/-- **Tensor products of corresponding presented objects correspond.** -/
def PObj.Corr.tensor {A B : PObj (genWordCat d G)} {A' B' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))}
    {a : NPair V W A.X A'.X} {b : NPair V W B.X B'.X} (cA : A'.Corr Ψ ix hV hW A a) (cB : B'.Corr Ψ ix hV hW B b) :
    (A'.tensor B').Corr Ψ ix hV hW (A.tensor B) (a.tensor b) where
  e := cA.e.prodCongr cB.e
  hP p := by
    show Word.tensor (A'.P p.1) (B'.P p.2) = Word.tensor (A.P (cA.e p.1)) (B.P (cB.e p.2))
    rw [cA.hP, cB.hP]
  hj p := by
    change (A'.j p.1 ⊗ₘ B'.j p.2) ≫ eqToHom (congrArg₂ (· ⊗ ·) (congrArg (real (gl R' D')) (cA.hP p.1))
        (congrArg (real (gl R' D')) (cB.hP p.2))) =
      tm Ψ (a.tensor b)
        ((NPair.word V W ix hV hW (A.P (cA.e p.1))).tensor (NPair.word V W ix hV hW (B.P (cB.e p.2))))
        (A.j (cA.e p.1) ⊗ₘ B.j (cB.e p.2))
    rw [tm_tensor, ← cA.hj p.1, ← cB.hj p.2, eqToHom_tensor_eq (congrArg (real (gl R' D')) (cA.hP p.1))
      (congrArg (real (gl R' D')) (cB.hP p.2)), tensorHom_comp_tensorHom]
  hw _ := by
    show A'.w _ * B'.w _ = A.w _ * B.w _
    rw [cA.hw, cB.hw]
    rfl

/-- **Presentations through unitaries of corresponding presented objects correspond**, the unitaries carried. -/
def PObj.Corr.ofUnitary {B : PObj (genWordCat d G)} {B' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))}
    {b : NPair V W B.X B'.X} (cB : B'.Corr Ψ ix hV hW B b) {X : C} {X' : C'} (a : NPair V W X X') (e : X ⟶ B.X)
    (he he') (he₁ he₁') :
    (Pres.ofUnitary B' (tm Ψ a b e) he₁ he₁').obj.Corr Ψ ix hV hW (Pres.ofUnitary B e he he').obj a where
  e := cB.e
  hP := cB.hP
  hj i := by
    change (tm Ψ a b e ≫ B'.j i) ≫ eqToHom (congrArg (real (gl R' D')) (cB.hP i)) =
      tm Ψ a (NPair.word V W ix hV hW (B.P (cB.e i))) (e ≫ B.j (cB.e i))
    rw [Category.assoc]
    exact (congrArg (tm Ψ a b e ≫ ·) (cB.hj i)).trans (tm_comp _ _ _ _ _).symm
  hw := cB.hw

/-- **A presented object as a presentation of its own object corresponds** when the object does. -/
def PObj.Corr.pres {A : PObj (genWordCat d G)} {A' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))}
    {a : NPair V W A.X A'.X} (cA : A'.Corr Ψ ix hV hW A a) : A'.pres.obj.Corr Ψ ix hV hW A.pres.obj a := cA

end Corr

end SymPlGH.Decision.Spaces.Graded
