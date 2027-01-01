module

public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamilySum
public import SymPlGH.Evaluation.Odd.Record.RecordRealizeL

/-!
# The chain of the old reference over the field of the record (Section 15 and Lemma 15.23)

Section 15 and Lemma 15.23 (the entries of the datum lie in a number
field), Theorem 13.16 and Lemma 13.19.

Let `L` be a field with a complex embedding, closed under the complex conjugation by a ring map `conj`. When the codes
of a family of Frobenius codes and their crossings are defined over `L` (`FrobCodeFamily.OverL`: entries in the image
of the embedding), so is every code diagram drawn from them (`FrobCodeFamily.DiagOverL`, closed under composition,
Kronecker products, the identifications of equal words, adjoints and differences), in particular the regular
projections, the products and units of the words, the permutation diagrams and the head diagrams
(`DiagOverL.injProj`, `DiagOverL.wordMul`, `DiagOverL.wordUnit`, `DiagOverL.permDiag`, `DiagOverL.headDiag`). A
family of COPY codes with crossings over `L` is over `L` (`CodeFamily.toFrob_overL`), and so is the sum of two
families over `L` along mixed crossings over `L` (`FrobCodeFamily.sum_overL`).

So, for the chain of the old reference into the regular frame of the extended family, when the coordinates of the
resolution of the frame and of the old reference are over `L`:

* the column map of the chain is over `L` (`FrameChain.chainK_overL`, `FrameChain.frameChainOf_K_overL`);
* the unit column of the old reference is over `L` (`SlotResolution.unitCol_overL`);
* the product and the unit of the regular frame in the coordinates of the resolution are over `L`
  (`FrameChain.compMul_overL`, `FrameChain.compUnit_overL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Record (MatOverL)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

variable {L : ExactFieldPresentation}

/-- The Kronecker product of maps of words over `L` is over `L`. -/
theorem wordKron_overL {σ : Type} {X : σ → Type} {v w v' w' : List σ} {f : Matrix (wordOf X v) (wordOf X w) ℂ}
    {g : Matrix (wordOf X v') (wordOf X w') ℂ} (hf : MatOverL L f) (hg : MatOverL L g) :
    MatOverL L (wordKron f g) :=
  (hf.kron hg).submatrix _ _

/-- **The unit column of a slot resolution is over `L`** when its coordinates are. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.unitCol_overL {σ : Type} [Fintype σ]
    [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
    (conj : L.K →+* L.K) (hc : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
    (hι : MatOverL L R.ι) : MatOverL L R.unitCol := by
  intro i _
  change (R.ιᴴ *ᵥ F.frameUnit sort) i ∈ _
  simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
  exact Subring.sum_mem _ fun x _ => hι.conjTranspose conj hc i x

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The codes and their crossings are defined over `L`**: the projection, the product and the unit of every code
and the crossing of every two codes. -/
structure OverL (L : ExactFieldPresentation) : Prop where
  P : ∀ s, MatOverL L (F.code s).P
  m : ∀ s, MatOverL L (F.code s).m
  η : ∀ s, MatOverL L (F.code s).η
  T : ∀ s t, MatOverL L (F.T s t)

/-- The identity of every word is over `L`. -/
theorem wordProj_overL (hF : F.OverL L) : ∀ w : List σ, MatOverL L (F.wordProj w)
  | [] => MatOverL.one
  | s :: w => by
    rw [wordProj_cons]
    exact wordKron_overL (f := F.projGen s) (fun _ _ => hF.P s _ _) (wordProj_overL hF w)

variable {F}

/-- **A code diagram over `L`.** -/
def DiagOverL (L : ExactFieldPresentation) {X Y : F.Diag} (f : X ⟶ Y) : Prop := MatOverL L f.1

namespace DiagOverL

/-- Identities have entries in the field `L`. -/
theorem id (hF : F.OverL L) (X : F.Diag) : DiagOverL L (𝟙 X) := F.wordProj_overL hF X.word

/-- Composites of L-rational diagrams have entries in the field `L`. -/
theorem comp {X Y Z : F.Diag} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : DiagOverL L f) (hg : DiagOverL L g) :
    DiagOverL L (f ≫ g) :=
  MatOverL.mul hg hf

/-- Tensor products of L-rational diagrams have entries in the field `L`. -/
theorem tensor {X Y Z W : F.Diag} {f : X ⟶ Y} {g : Z ⟶ W} (hf : DiagOverL L f) (hg : DiagOverL L g) :
    DiagOverL L (f ⊗ₘ g) :=
  wordKron_overL hf hg

/-- Transports along equalities of words have entries in the field `L`. -/
theorem eqToHom (hF : F.OverL L) {X Y : F.Diag} (h : X = Y) : DiagOverL L (CategoryTheory.eqToHom h) := by
  subst h
  rw [eqToHom_refl]
  exact id hF X

/-- Adjoints of L-rational diagrams have entries in the field `L` when `L` carries a conjugation
    compatible with its complex embedding. -/
theorem adjoint (conj : L.K →+* L.K) (hc : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
    {X Y : F.Diag} {f : X ⟶ Y} (hf : DiagOverL L f) : DiagOverL L ((Diag.monoidalDagger F).adjoint f) := by
  unfold DiagOverL
  rw [Diag.monoidalDagger_adjoint_val]
  exact MatOverL.conjTranspose hf conj hc

/-- Differences of L-rational diagrams have entries in the field `L`. -/
theorem sub {X Y : F.Diag} {f g : X ⟶ Y} (hf : DiagOverL L f) (hg : DiagOverL L g) : DiagOverL L (f - g) :=
  fun i j => Subring.sub_mem _ (hf i j) (hg i j)

/-- Zero maps have entries in the field `L`. -/
theorem zero {X Y : F.Diag} : DiagOverL L (0 : X ⟶ Y) := fun _ _ => Subring.zero_mem _

/-- The multiplication of each code have entries in the field `L`. -/
theorem mul (hF : F.OverL L) (s : σ) : DiagOverL L (F.mul s) :=
  MatOverL.submatrix (MatOverL.mul (MatOverL.mul (hF.P s) (hF.m s)) (MatOverL.kron (hF.P s) (hF.P s))) _ _

/-- The unit of each code have entries in the field `L`. -/
theorem unit (hF : F.OverL L) (s : σ) : DiagOverL L (F.unit s) :=
  MatOverL.submatrix (MatOverL.mul (hF.P s) (hF.η s)) _ _

/-- The self-crossings of the codes have entries in the field `L`. -/
theorem sym (hF : F.OverL L) (a c : σ) : DiagOverL L (F.sym a c) :=
  MatOverL.submatrix (MatOverL.mul (hF.T a c) (MatOverL.kron (hF.P a) (hF.P c))) _ _

/-- A L-rational diagram acting on the rest of a word after a letter has entries in the field `L`. -/
theorem onRest (hF : F.OverL L) (c : σ) {w w' : List σ} {f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩} (hf : DiagOverL L f) :
    DiagOverL L (F.onRest c f) :=
  (id hF _).tensor hf

/-- A L-rational diagram acting on the first two letters of a word has entries in the field `L`. -/
theorem onFirstTwo (hF : F.OverL L) {a b a' b' : σ} (w : List σ) {f : (⟨[a, b]⟩ : F.Diag) ⟶ ⟨[a', b']⟩}
    (hf : DiagOverL L f) : DiagOverL L (F.onFirstTwo w f) :=
  hf.tensor (id hF _)

/-- The crossings of a letter back through a word have entries in the field `L`. -/
theorem crossBack (hF : F.OverL L) (c : σ) : ∀ w rest : List σ, DiagOverL L (F.crossBack c w rest)
  | [], _ => id hF _
  | b :: w, rest => (onRest hF b (crossBack hF c w rest)).comp (onFirstTwo hF _ (sym hF b c))

/-- The unit of every word have entries in the field `L`. -/
theorem wordUnit (hF : F.OverL L) : ∀ w : List σ, DiagOverL L (F.wordUnit w)
  | [] => id hF _
  | c :: w => (unit hF c).tensor (wordUnit hF w)

/-- The multiplication of every word have entries in the field `L`. -/
theorem wordMul (hF : F.OverL L) : ∀ w : List σ, DiagOverL L (F.wordMul w)
  | [] => id hF _
  | c :: w => (onRest hF c (crossBack hF c w w)).comp ((mul hF c).tensor (wordMul hF w))

/-- The moves of a letter to the front of a word have entries in the field `L`. -/
theorem toFront (hF : F.OverL L) : ∀ (u : List σ) (j : Fin u.length), DiagOverL L (F.toFront u j)
  | _ :: _, ⟨0, _⟩ => id hF _
  | c :: u, ⟨j + 1, hj⟩ =>
    (onRest hF c (toFront hF u ⟨j, Nat.lt_of_succ_lt_succ hj⟩)).comp (onFirstTwo hF _ (sym hF _ _))

/-- The permutation diagrams of words have entries in the field `L`. -/
theorem permDiag (hF : F.OverL L) : ∀ (v u : List σ) (π : Fin v.length ≃ Fin u.length)
    (h : ∀ i, u.get (π i) = v.get i), DiagOverL L (F.permDiag v u π h)
  | [], _, _, _ => eqToHom hF _
  | d :: v, u, π, _ =>
    (toFront hF u (π 0)).comp ((eqToHom hF _).comp (onRest hF d (permDiag hF v _ _ _)))

variable (conj : L.K →+* L.K) (hc : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
include conj hc

/-- The pair test of each sort have entries in the field `L`. -/
theorem pairTest (hF : F.OverL L) (s : σ) : DiagOverL L (F.pairTest s) :=
  (mul hF s).comp ((mul hF s).adjoint conj hc)

/-- The equality tests have entries in the field `L`. -/
theorem eqTest (hF : F.OverL L) (c d : σ) : DiagOverL L (F.eqTest c d) := by
  unfold FrobCodeFamily.eqTest
  split
  · rename_i h
    subst h
    exact pairTest conj hc hF c
  · exact zero

/-- The first-distinct projections have entries in the field `L`. -/
theorem firstDistinct (hF : F.OverL L) (c : σ) : ∀ w : List σ, DiagOverL L (F.firstDistinct c w)
  | [] => id hF _
  | d :: w => (onFirstTwo hF w ((id hF _).sub (eqTest conj hc hF c d))).comp ((onFirstTwo hF w (sym hF c d)).comp
      ((onRest hF d (firstDistinct hF c w)).comp (onFirstTwo hF w (sym hF d c))))

/-- The injectivity projections of words have entries in the field `L`. -/
theorem injProj (hF : F.OverL L) : ∀ w : List σ, DiagOverL L (F.injProj w)
  | [] => id hF _
  | c :: w => (firstDistinct conj hc hF c w).comp (onRest hF c (injProj hF w))

/-- **The head diagram is over `L`.** -/
theorem headDiag (hF : F.OverL L) (a b w : List σ) (π : Fin w.length ≃ Fin (b ++ a).length)
    (hπ : ∀ i, (b ++ a).get (π i) = w.get i) : DiagOverL L (F.headDiag a b w π hπ) :=
  (((wordUnit hF b).comp (injProj conj hc hF b)).tensor (id hF _)).comp (permDiag hF _ _ _ _)

end DiagOverL

end FrobCodeFamily

namespace FrameChain

open FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F) (b : List (σ ⊕ τ)) (π : Fin C.frameWord.length ≃ Fin (b ++ oldWord τ O.sort).length)
  (hπ : ∀ i, (b ++ oldWord τ O.sort).get (π i) = C.frameWord.get i)
  (conj : L.K →+* L.K) (hc : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
  {k' : ℕ} (R'' : C.FrameResolution k')

include conj hc

/-- **The head diagram on the tuples of the opening is over `L`.** -/
theorem headMat_overL (hΦ : (F.toFrob.sum G M).OverL L) : MatOverL L (headMat F G M C O b π hπ) :=
  MatOverL.submatrix (DiagOverL.headDiag conj hc hΦ _ _ _ π hπ) _ _

/-- **The column map of the chain is over `L`.** -/
theorem chainK_overL (hΦ : (F.toFrob.sum G M).OverL L) (hR'' : MatOverL L R''.ι) (hO : MatOverL L O.res.ι) :
    MatOverL L (chainK F G M C O b π hπ R'') := by
  have hJ : MatOverL L (Jw F G M C R'') := hR''
  exact ((hJ.conjTranspose conj hc).mul (headMat_overL F G M C O b π hπ conj hc hΦ)).mul hO

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
