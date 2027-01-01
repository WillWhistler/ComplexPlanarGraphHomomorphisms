module

public import SymPlGH.Evaluation.Odd.Codes.FrobSlotFrame
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierCable
public import SymPlGH.Core.AlgebraicMatrixEntries

/-!
# Algebraic entries of the code diagrams

Lemma 15.23 (the entries of the datum lie in a number field), Section 13.

When the codes of a family of Frobenius codes and their crossings have algebraic entries (`FrobCodeFamily.Algebraic`),
so does every code diagram drawn from them by composition, Kronecker product, the identifications of equal words,
adjoints and differences (`FrobCodeFamily.DiagAlg`, closed under these operations). In particular:

* the regular projection, the slotwise product and the units of every word, the permutation diagrams and the slot
  embeddings (`DiagAlg.injProj`, `DiagAlg.wordMul`, `DiagAlg.wordUnit`, `DiagAlg.permDiag`, `DiagAlg.slotEmb`);
* the projection, product and unit of the regular frame, its full product and unit, the slot exchanges and the slot
  embeddings of the points (`Coords.frameCode_P_algebraic`, `Coords.frameCode_m_algebraic`,
  `Coords.frameCode_η_algebraic`, `Coords.fullMul_algebraic`, `Coords.fullUnit_algebraic`,
  `Coords.exchMat_algebraic`, `Coords.gmat_algebraic`);
* the cable of a carrier with algebraic passages, over every word (`Carrier.cable_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

/-- The difference of two algebraic numbers is algebraic. -/
theorem isAlgebraic_sub_complex {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a - b) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sub_mem (mem_algebraicClosure_iff.mpr ha)
    (mem_algebraicClosure_iff.mpr hb))

/-- The Kronecker product of maps of words with algebraic entries has algebraic entries. -/
theorem wordKron_algebraic {σ : Type} {X : σ → Type} {v w v' w' : List σ} {f : Matrix (wordOf X v) (wordOf X w) ℂ}
    {g : Matrix (wordOf X v') (wordOf X w') ℂ} (hf : ∀ i j, IsAlgebraic ℚ (f i j))
    (hg : ∀ i j, IsAlgebraic ℚ (g i j)) : ∀ i j, IsAlgebraic ℚ (wordKron f g i j) :=
  SymPlGH.AlgEntries.submatrix (SymPlGH.AlgEntries.kronecker hf hg) _ _

/-- The successive passage of two passages with algebraic entries has algebraic entries. -/
theorem successiveCablePassage_algebraic {Y U S : Type} [Fintype Y] {A : Matrix (Y × U) (U × Y) ℂ}
    {B : Matrix (Y × S) (S × Y) ℂ} (hA : ∀ p q, IsAlgebraic ℚ (A p q)) (hB : ∀ p q, IsAlgebraic ℚ (B p q)) :
    ∀ p q, IsAlgebraic ℚ (successiveCablePassage A B p q) := fun p q =>
  SymPlGH.AlgEntries.mul (M := passageBlock A p.2.1 q.1.1) (N := passageBlock B p.2.2 q.1.2)
    (fun _ _ => hA _ _) (fun _ _ => hB _ _) p.1 q.2

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The codes and their crossings have algebraic entries** (Section 15): the projection, the product and the unit of
every code and the crossing of every two codes. -/
structure Algebraic : Prop where
  P : ∀ s a b, IsAlgebraic ℚ ((F.code s).P a b)
  m : ∀ s a p, IsAlgebraic ℚ ((F.code s).m a p)
  η : ∀ s a u, IsAlgebraic ℚ ((F.code s).η a u)
  T : ∀ s t p q, IsAlgebraic ℚ (F.T s t p q)

/-- **A family of COPY codes with algebraic crossings is algebraic**: the projections are identities, the products
and units have entries `0` and `1`. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.toFrob_algebraic {F : SymPlGH.Evaluation.Frames.CodeFamily σ}
    (hcross : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y)) : F.toFrob.Algebraic where
  P _ := SymPlGH.AlgEntries.one
  m _ a p := by
    show IsAlgebraic ℚ (if p.1 = a ∧ p.2 = a then (1 : ℂ) else 0)
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  η _ _ _ := isAlgebraic_one
  T := hcross

/-- The identity of every word has algebraic entries. -/
theorem wordProj_algebraic (hF : F.Algebraic) : ∀ w : List σ, ∀ i j, IsAlgebraic ℚ (F.wordProj w i j)
  | [] => SymPlGH.AlgEntries.one
  | s :: w => by
    rw [wordProj_cons]
    exact wordKron_algebraic (f := F.projGen s) (fun _ _ => hF.P s _ _) (wordProj_algebraic hF w)

variable {F}

/-- **A code diagram with algebraic entries.** -/
def DiagAlg {X Y : F.Diag} (f : X ⟶ Y) : Prop := ∀ i j, IsAlgebraic ℚ (f.1 i j)

namespace DiagAlg

/-- Identities have algebraic entries. -/
theorem id (hF : F.Algebraic) (X : F.Diag) : DiagAlg (𝟙 X) := F.wordProj_algebraic hF X.word

/-- Composites of algebraic diagrams have algebraic entries. -/
theorem comp {X Y Z : F.Diag} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : DiagAlg f) (hg : DiagAlg g) : DiagAlg (f ≫ g) :=
  SymPlGH.AlgEntries.mul hg hf

/-- Tensor products of algebraic diagrams have algebraic entries. -/
theorem tensor {X Y Z W : F.Diag} {f : X ⟶ Y} {g : Z ⟶ W} (hf : DiagAlg f) (hg : DiagAlg g) :
    DiagAlg (f ⊗ₘ g) :=
  wordKron_algebraic hf hg

/-- Transports along equalities of words have algebraic entries. -/
theorem eqToHom (hF : F.Algebraic) {X Y : F.Diag} (h : X = Y) : DiagAlg (CategoryTheory.eqToHom h) := by
  subst h
  rw [eqToHom_refl]
  exact id hF X

/-- Adjoints of algebraic diagrams have algebraic entries. -/
theorem adjoint {X Y : F.Diag} {f : X ⟶ Y} (hf : DiagAlg f) : DiagAlg ((Diag.monoidalDagger F).adjoint f) := by
  intro i j
  rw [Diag.monoidalDagger_adjoint_val]
  exact SymPlGH.AlgEntries.conjTranspose hf i j

/-- Differences of algebraic diagrams have algebraic entries. -/
theorem sub {X Y : F.Diag} {f g : X ⟶ Y} (hf : DiagAlg f) (hg : DiagAlg g) : DiagAlg (f - g) := fun i j =>
  isAlgebraic_sub_complex (hf i j) (hg i j)

/-- Zero maps have algebraic entries. -/
theorem zero {X Y : F.Diag} : DiagAlg (0 : X ⟶ Y) := fun _ _ => isAlgebraic_zero

/-- The multiplication of each code have algebraic entries. -/
theorem mul (hF : F.Algebraic) (s : σ) : DiagAlg (F.mul s) :=
  SymPlGH.AlgEntries.submatrix (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul (hF.P s) (hF.m s))
    (SymPlGH.AlgEntries.kronecker (hF.P s) (hF.P s))) _ _

/-- The unit of each code have algebraic entries. -/
theorem unit (hF : F.Algebraic) (s : σ) : DiagAlg (F.unit s) :=
  SymPlGH.AlgEntries.submatrix (SymPlGH.AlgEntries.mul (hF.P s) (hF.η s)) _ _

/-- The self-crossings of the codes have algebraic entries. -/
theorem sym (hF : F.Algebraic) (a c : σ) : DiagAlg (F.sym a c) :=
  SymPlGH.AlgEntries.submatrix (SymPlGH.AlgEntries.mul (hF.T a c)
    (SymPlGH.AlgEntries.kronecker (hF.P a) (hF.P c))) _ _

/-- A algebraic diagram acting on the rest of a word after a letter has algebraic entries. -/
theorem onRest (hF : F.Algebraic) (c : σ) {w w' : List σ} {f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩} (hf : DiagAlg f) :
    DiagAlg (F.onRest c f) :=
  (id hF _).tensor hf

/-- A algebraic diagram acting on the first two letters of a word has algebraic entries. -/
theorem onFirstTwo (hF : F.Algebraic) {a b a' b' : σ} (w : List σ) {f : (⟨[a, b]⟩ : F.Diag) ⟶ ⟨[a', b']⟩}
    (hf : DiagAlg f) : DiagAlg (F.onFirstTwo w f) :=
  hf.tensor (id hF _)

/-- The crossings of a letter back through a word have algebraic entries. -/
theorem crossBack (hF : F.Algebraic) (c : σ) : ∀ w rest : List σ, DiagAlg (F.crossBack c w rest)
  | [], _ => id hF _
  | b :: w, rest => (onRest hF b (crossBack hF c w rest)).comp (onFirstTwo hF _ (sym hF b c))

/-- The unit of every word have algebraic entries. -/
theorem wordUnit (hF : F.Algebraic) : ∀ w : List σ, DiagAlg (F.wordUnit w)
  | [] => id hF _
  | c :: w => (unit hF c).tensor (wordUnit hF w)

/-- The multiplication of every word have algebraic entries. -/
theorem wordMul (hF : F.Algebraic) : ∀ w : List σ, DiagAlg (F.wordMul w)
  | [] => id hF _
  | c :: w => (onRest hF c (crossBack hF c w w)).comp ((mul hF c).tensor (wordMul hF w))

/-- The pair test of each sort have algebraic entries. -/
theorem pairTest (hF : F.Algebraic) (s : σ) : DiagAlg (F.pairTest s) :=
  (mul hF s).comp (mul hF s).adjoint

/-- The equality tests have algebraic entries. -/
theorem eqTest (hF : F.Algebraic) (c d : σ) : DiagAlg (F.eqTest c d) := by
  unfold FrobCodeFamily.eqTest
  split
  · rename_i h
    subst h
    exact pairTest hF c
  · exact zero

/-- The first-distinct projections have algebraic entries. -/
theorem firstDistinct (hF : F.Algebraic) (c : σ) : ∀ w : List σ, DiagAlg (F.firstDistinct c w)
  | [] => id hF _
  | d :: w => (onFirstTwo hF w ((id hF _).sub (eqTest hF c d))).comp ((onFirstTwo hF w (sym hF c d)).comp
      ((onRest hF d (firstDistinct hF c w)).comp (onFirstTwo hF w (sym hF d c))))

/-- The injectivity projections of words have algebraic entries. -/
theorem injProj (hF : F.Algebraic) : ∀ w : List σ, DiagAlg (F.injProj w)
  | [] => id hF _
  | c :: w => (firstDistinct hF c w).comp (onRest hF c (injProj hF w))

/-- The moves of a letter to the front of a word have algebraic entries. -/
theorem toFront (hF : F.Algebraic) : ∀ (u : List σ) (j : Fin u.length), DiagAlg (F.toFront u j)
  | _ :: _, ⟨0, _⟩ => id hF _
  | c :: u, ⟨j + 1, hj⟩ =>
    (onRest hF c (toFront hF u ⟨j, Nat.lt_of_succ_lt_succ hj⟩)).comp (onFirstTwo hF _ (sym hF _ _))

/-- The permutation diagrams of words have algebraic entries. -/
theorem permDiag (hF : F.Algebraic) : ∀ (v u : List σ) (π : Fin v.length ≃ Fin u.length)
    (h : ∀ i, u.get (π i) = v.get i), DiagAlg (F.permDiag v u π h)
  | [], _, _, _ => eqToHom hF _
  | d :: v, u, π, _ =>
    (toFront hF u (π 0)).comp ((eqToHom hF _).comp (onRest hF d (permDiag hF v _ _ _)))

/-- The insertions of a letter into a word have algebraic entries. -/
theorem insertAt (hF : F.Algebraic) : ∀ (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s),
    DiagAlg (F.insertAt w p s h)
  | [], p, _, _ => p.elim0
  | c :: w, ⟨0, _⟩, s, h => by
    subst h
    exact (id hF _).tensor (wordUnit hF w)
  | c :: _, ⟨q + 1, hq⟩, s, h => (unit hF c).tensor (insertAt hF _ ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h)

/-- The slot embeddings have algebraic entries. -/
theorem slotEmb (hF : F.Algebraic) (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) :
    DiagAlg (F.slotEmb w p s h) :=
  (insertAt hF w p s h).comp (injProj hF w)

end DiagAlg

namespace Coords

variable (C : F.Coords)

/-- **The projection of the regular frame has algebraic entries.** -/
theorem frameCode_P_algebraic (hF : F.Algebraic) : ∀ a b, IsAlgebraic ℚ (C.frameCode.P a b) :=
  DiagAlg.injProj hF C.frameWord

/-- **The full product of the regular frame has algebraic entries.** -/
theorem fullMul_algebraic (hF : F.Algebraic) : ∀ a p, IsAlgebraic ℚ (C.fullMul a p) :=
  SymPlGH.AlgEntries.submatrix (DiagAlg.wordMul hF C.frameWord) _ _

/-- **The full unit of the regular frame has algebraic entries.** -/
theorem fullUnit_algebraic (hF : F.Algebraic) : ∀ a u, IsAlgebraic ℚ (C.fullUnit a u) :=
  DiagAlg.wordUnit hF C.frameWord

/-- **The slot exchanges have algebraic entries.** -/
theorem exchMat_algebraic (hF : F.Algebraic) (g : C.SlotPerm) : ∀ a b, IsAlgebraic ℚ (C.exchMat g a b) :=
  DiagAlg.permDiag hF _ _ _ _

/-- **The slot embeddings of the points have algebraic entries.** -/
theorem gmat_algebraic (hF : F.Algebraic) (s : σ) (x : C.X s) : ∀ a h, IsAlgebraic ℚ (C.gmat s x a h) :=
  SymPlGH.AlgEntries.submatrix (DiagAlg.slotEmb hF _ _ _ _) _ _

end Coords

namespace Carrier

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A carrier with algebraic passages** (Section 15). -/
def Algebraic (V : F.Carrier Y) : Prop := ∀ s p q, IsAlgebraic ℚ (V.pass s p q)

/-- **The cable of a carrier with algebraic passages has algebraic entries**, over every word. -/
theorem cable_algebraic (V : F.Carrier Y) (hV : V.Algebraic) : ∀ w : List σ, ∀ p q, IsAlgebraic ℚ (V.cable w p q)
  | [] => by
    rw [V.cable_nil]
    exact SymPlGH.AlgEntries.submatrix SymPlGH.AlgEntries.one _ _
  | s :: w => by
    rw [V.cable_cons]
    exact successiveCablePassage_algebraic (hV s) (cable_algebraic V hV w)

end Carrier

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
