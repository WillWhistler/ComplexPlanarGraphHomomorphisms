module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupFramesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Labelled frames of the atoms of type Q whose families are sums of indexed families

See Lemmas 17.26 and 17.27: the tags and labels are fixed before the bits are summed.

Let the restriction of the family of every atom to the live coordinates be the sum, over a finite family of indices of
the atom, of the families of its indexed atoms, each with a bit split. Then the padded sums over the indices of the
blocks of type Q of the indexed atoms are intertwined with the fibre blocks by the graded frames of the whole fibre
(`QTuplesF.rel_padded_liveSum`), and have labelled frames with reflections (`QTuplesF.atomFramesFSum`), also with the
pure cups of type Q (`QTuplesF.capFramesFSum`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

namespace LabelProp

section Sums

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  (K : KronCoords n J₀) {E : A → Type} [∀ a, Fintype (E a)]

/-- **The image of a finite sum of matrices under a ring map** is the sum of the images. -/
theorem map_sum_univ {X ι₁ ι₂ : Type} [Fintype X] {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (M : X → Matrix ι₁ ι₂ R) : (∑ x, M x).map φ = ∑ x, (M x).map φ := by
  ext i j
  simp [Matrix.sum_apply]

/-- **The fibre block of a sum of indexed families is the sum of their fibre blocks.** -/
theorem fibreBlkK_sum
    (ΨE : ∀ (pa : Σ a, E a) (_ _ : J₀), Matrix (WordIdx K.dim (out pa.1)) (WordIdx K.dim (inp pa.1)) ℂ)
    (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ)
    (hsumE : ∀ a b c, ∑ ε, ΨE ⟨a, ε⟩ b c = Ψk a b c) (a : A) (p : Path J₀ (inp a)) (q : Path J₀ (out a)) :
    fibreBlkK K Ψk a p q =
      ∑ ε, fibreBlkK K (inp := fun pa : Σ a, E a => inp pa.1) (out := fun pa => out pa.1) ΨE ⟨a, ε⟩ p q := by
  classical
  ext j i
  have h := fun (M : E a → Matrix (WordIdx K.dim (out a)) (WordIdx K.dim (inp a)) ℂ) =>
    Matrix.sum_apply j i Finset.univ M
  rw [h]
  simp only [fibreBlkK]
  split_ifs
  · rw [← hsumE, h]
  · simp

end Sums

end LabelProp

section Frames

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  (σ : P.K →+* P.K) (hκσ : ∀ x, κ (σ x) = star (κ x))
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]

open scoped Ribbon.Notation.K₀_2

namespace QTuplesF

variable {C : QCoordsK (liveCoords K₀ live)} {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} {s : Fin n → ℕ}
  (Q : QTuplesF C G k s) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) {dQ : Fin n → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (C.μx x))

variable {A : Type} {inp out : A → List (Fin n)} {E : A → Type} [∀ a, Fintype (E a)]

/-- **The relation (E) of a padded sum of strand matrices of type Q through the live coordinates**
(Lemma 17.27, type Q):
when the restriction of the family to the live coordinates is the sum of indexed families (`hsumE`), each with a bit
split, and the block is the sum over the indices of the Kronecker products of matrix parts intertwined with the
restricted matrix parts of the indexed splits. -/
theorem rel_padded_liveSum
    (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx (pdim Φ (someL σ')) (out k)) (WordIdx (pdim Φ (someL σ')) (inp k)) ℂ)
    (hΨ : ∀ k a c j i, (¬ AllLive K₀ live (out k) j ∨ ¬ AllLive K₀ live (inp k) i) → Ψk k a c j i = 0)
    (ΨE : ∀ (pa : Σ a, E a) (_ _ : J₀),
      Matrix (WordIdx (liveCoords K₀ live).dim (out pa.1)) (WordIdx (liveCoords K₀ live).dim (inp pa.1)) ℂ)
    (S : QSplitK (liveCoords K₀ live) (inp := fun pa : Σ a, E a => inp pa.1) (out := fun pa => out pa.1) ΨE C)
    (hsumE : ∀ a b c, ∑ ε, ΨE ⟨a, ε⟩ b c = liveFam K₀ live Ψk a b c)
    (Bk : ∀ a, Path J₀ (inp a) → Path J₀ (out a) → Matrix (WordIdx dQ (out a)) (WordIdx dQ (inp a)) ℂ)
    (a : A) (p : Path J₀ (inp a)) (q : Path J₀ (out a))
    (M₀ : E a → Fin 2 → Matrix (WordIdx (fun x => sd ^ s x) (out a)) (WordIdx (fun x => sd ^ s x) (inp a)) ℂ)
    (hBk : Bk a p q = ∑ ε, ∑ τ, krW spS (M₀ ε τ) (S.Bt ⟨a, ε⟩ (p 0) (p (Fin.last _)) τ))
    (hM₀ : ∀ ε τ, M₀ ε τ * wordFrame (Q.W₀ crd) (inp a) p = wordFrame (Q.W₀ crd) (out a) q * S.blk₀ ⟨a, ε⟩ p q τ)
    (hP : ∀ ε τ, M₀ ε τ * (wordFrame (Q.W₀ crd) (inp a) p * (wordFrame (Q.W₀ crd) (inp a) p)ᴴ) = M₀ ε τ) :
    padBlk (qBitEmbK Q.hμ spS) Bk a p q * wordFrame (Q.Wfull crd) (inp a) p =
      wordFrame (Q.Wfull crd) (out a) q * fibreBlkK K₀ Ψk a p q := by
  have hemb := qBitEmbK_injective Q.hμ spS Q.pos
  set Ef := embFrame (K := ℂ) (Λ := J₀) (qBitEmbK Q.hμ spS) with hE
  have hrel : padBlk (qBitEmbK Q.hμ spS) Bk a p q * wordFrame (Q.Wl crd spS) (inp a) p =
      wordFrame (Q.Wl crd spS) (out a) q * fibreBlkK (liveCoords K₀ live) (liveFam K₀ live Ψk) a p q := by
    have hW : ∀ w, wordFrame (Q.Wl crd spS) w =
        fun p => wordFrame Ef w p * wordFrame (qFrame spS C.sp (Q.W₀ crd)) w p :=
      fun w => funext fun p => wordFrame_mulL Ef (qFrame spS C.sp (Q.W₀ crd)) w p
    rw [hW, hW, ← Matrix.mul_assoc, padBlk_frame _ hemb, Matrix.mul_assoc, Matrix.mul_assoc, hBk]
    first | refine congrArg (fun t => t * _) ?_ | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    have hsm := fun (X : E a → Matrix (WordIdx dQ (out a)) (WordIdx dQ (inp a)) ℂ) =>
      Matrix.sum_mul Finset.univ X (wordFrame (qFrame spS C.sp (Q.W₀ crd)) (inp a) p)
    have hms := fun (X : E a → Matrix (WordIdx (liveCoords K₀ live).dim (out a))
        (WordIdx (liveCoords K₀ live).dim (inp a)) ℂ) =>
      Matrix.mul_sum Finset.univ X (wordFrame (qFrame spS C.sp (Q.W₀ crd)) (out a) q)
    rw [fibreBlkK_sum (liveCoords K₀ live) ΨE (liveFam K₀ live Ψk) hsumE a p q, hsm, hms]
    refine Finset.sum_congr rfl fun ε _ => ?_
    exact qAtom_frameK (liveCoords K₀ live) (inp := fun pa : Σ a, E a => inp pa.1) (out := fun pa => out pa.1) ΨE S
      spS (Q.W₀ crd) ⟨a, ε⟩ p q (M₀ ε) (hM₀ ε)
  refine rel_full_of_live K₀ live Ψk hΨ (Q.Wfull crd) (Q.Wl crd spS)
    (fun x l m τ t' => Q.grFrame_live crd spS x l m τ t') a p q _ hrel fun σ i hi => ?_
  -- the columns of the padded block lie in the range of the live frames
  have hcol : padBlk (qBitEmbK Q.hμ spS) Bk a p q * wordFrame (Q.Wl crd spS) (inp a) p *
      (wordFrame (Q.Wl crd spS) (inp a) p)ᴴ = padBlk (qBitEmbK Q.hμ spS) Bk a p q := by
    rw [Q.wordFrame_Wl crd spS, padBlk_eq_conj, conjTranspose_mul]
    have e1 : wordFrame Ef (out a) q * Bk a p q * (wordFrame Ef (inp a) p)ᴴ *
        (wordFrame Ef (inp a) p * krFrame spS C.sp (wordFrame (Q.W₀ crd) (inp a) p)) *
        ((krFrame spS C.sp (wordFrame (Q.W₀ crd) (inp a) p))ᴴ * (wordFrame Ef (inp a) p)ᴴ) =
        wordFrame Ef (out a) q * (Bk a p q * (krFrame spS C.sp (wordFrame (Q.W₀ crd) (inp a) p) *
          (krFrame spS C.sp (wordFrame (Q.W₀ crd) (inp a) p))ᴴ)) * (wordFrame Ef (inp a) p)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (wordFrame Ef (inp a) p)ᴴ, embFrame_word_isom _ hemb, Matrix.one_mul]
    rw [e1, krFrame_mul_conj, hBk]
    congr 2
    rw [Matrix.sum_mul Finset.univ (fun ε => ∑ τ, krW spS (M₀ ε τ) (S.Bt ⟨a, ε⟩ (p 0) (p (Fin.last _)) τ))]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [krW_mul, Matrix.mul_one, hP ε τ]
  rw [← hcol, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : ((wordFrame (Q.Wl crd spS) (inp a) p)ᴴ * wordFrame (Q.Wfull crd) (inp a) p) j i = 0 := by
    rw [wordFrame_conjTranspose, ← wordFrame_mulL]
    by_contra hne
    exact hi ⟨j, (wordFrame_eq_embW (liveEmbL K₀ live) _
      (fun x l m t' t h => Q.Wl_conj_Wfull_ne crd spS x l m t' t h) (inp a) p j i hne).symm⟩
  rw [h0, mul_zero]

/-- **The padded sums over the indices of the blocks of the indexed atoms of type Q.** -/
def qPadBlkFSum {K : Type} [CommRing K]
    (M₀s : ∀ pa : Σ a, E a, Path J₀ (inp pa.1) → Path J₀ (out pa.1) → Fin 2 →
      Matrix (WordIdx (fun x => sd ^ s x) (out pa.1)) (WordIdx (fun x => sd ^ s x) (inp pa.1)) K)
    (Bs : ∀ pa : Σ a, E a, Path J₀ (inp pa.1) → Path J₀ (out pa.1) → Fin 2 →
      Matrix (WordIdx C.μx (out pa.1)) (WordIdx C.μx (inp pa.1)) K) :
    ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd * 2) s) (out a)) (WordIdx (strandDim (d := sd * 2) s) (inp a)) K :=
  padBlk (qBitEmbK Q.hμ spS) fun a p q => ∑ ε : E a, ∑ τ, krW spS (M₀s ⟨a, ε⟩ p q τ) (Bs ⟨a, ε⟩ p q τ)

include hκσ in
/-- **Labelled frames with reflections of the padded sums of the indexed atoms of type Q in the graded frames of the
whole fibre** (Lemma 17.27): for atoms whose families vanish off the tuples of live letters (`hlive`), when the
restriction of the family at every tuple of tags is the sum of indexed families (`hsumE`) with bit splits (`Sq`), from
the bit parts of the splits (`hB`), the relations of the matrix parts with the restricted matrix parts through the
frames of the matrix parts and of their conjugate transposes (`hM₀`, `hM₀R`), and the matrix parts lying in the range
of these frames on both sides (`hP`, `hPR`), at every indexed atom of an atom of the set. -/
def atomFramesFSum (S : Set A) (kt : ℕ)
    (legs : A → ℕ) (idx : ∀ a, Fin (legs a) → ℕ) (idx_lt : ∀ a ∈ S, ∀ i, idx a i < kt)
    (Ψ : ∀ a, PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)
    (Gm : ∀ a, Mat F.dim (ofList (someL σ') (inp a)) (.tensor (ofList (someL σ') (out a)) (kWord (legs a))))
    (G_real : ∀ a, RReal (Gm a)) (dec : ∀ a, LegDecomp Cf (Gm a) (G_real a).mem (Ψ a))
    (hlive : ∀ t : Fin kt → Fin d, ∀ a b c j i,
      (¬ AllLive K₀ live (out a) j ∨ ¬ AllLive K₀ live (inp a) i) →
        kronFam Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a b c j i = 0)
    (ΨE : (Fin kt → Fin d) → ∀ (pa : Σ a, E a) (_ _ : J₀),
      Matrix (WordIdx (liveCoords K₀ live).dim (out pa.1)) (WordIdx (liveCoords K₀ live).dim (inp pa.1)) ℂ)
    (Sq : ∀ t : Fin kt → Fin d,
      QSplitK (liveCoords K₀ live) (inp := fun pa : Σ a, E a => inp pa.1) (out := fun pa => out pa.1) (ΨE t) C)
    (hsumE : ∀ t a b c, ∑ ε, ΨE t ⟨a, ε⟩ b c =
      liveFam K₀ live (kronFam Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a)))) a b c)
    (M₀s : (Fin kt → Fin d) → ∀ pa : Σ a, E a, Path J₀ (inp pa.1) → Path J₀ (out pa.1) → Fin 2 →
      Matrix (WordIdx (fun x => sd ^ s x) (out pa.1)) (WordIdx (fun x => sd ^ s x) (inp pa.1)) P.K)
    (Bs : (Fin kt → Fin d) → ∀ pa : Σ a, E a, Path J₀ (inp pa.1) → Path J₀ (out pa.1) → Fin 2 →
      Matrix (WordIdx C.μx (out pa.1)) (WordIdx C.μx (inp pa.1)) P.K)
    (hB : ∀ t, ∀ pa : Σ a, E a, pa.1 ∈ S → ∀ (p : Path J₀ (inp pa.1)) (q : Path J₀ (out pa.1)), EndsAgree p q →
      ∀ τ, (Bs t pa p q τ).map κ = (Sq t).Bt pa (p 0) (p (Fin.last _)) τ)
    (hM₀ : ∀ t, ∀ pa : Σ a, E a, pa.1 ∈ S → ∀ (p : Path J₀ (inp pa.1)) (q : Path J₀ (out pa.1)), EndsAgree p q →
      ∀ τ, (M₀s t pa p q τ).map κ * wordFrame (Q.W₀ crd) (inp pa.1) p =
        wordFrame (Q.W₀ crd) (out pa.1) q * (Sq t).blk₀ pa p q τ)
    (hM₀R : ∀ t, ∀ pa : Σ a, E a, pa.1 ∈ S → ∀ (p : Path J₀ (inp pa.1)) (q : Path J₀ (out pa.1)), EndsAgree p q →
      ∀ τ, ((M₀s t pa p q τ).map κ)ᴴ * wordFrame (Q.W₀ crd) (out pa.1) q =
        wordFrame (Q.W₀ crd) (inp pa.1) p * ((Sq t).blk₀ pa p q τ)ᴴ)
    (hP : ∀ t, ∀ pa : Σ a, E a, pa.1 ∈ S → ∀ (p : Path J₀ (inp pa.1)) (q : Path J₀ (out pa.1)), EndsAgree p q →
      ∀ τ, (M₀s t pa p q τ).map κ * (wordFrame (Q.W₀ crd) (inp pa.1) p * (wordFrame (Q.W₀ crd) (inp pa.1) p)ᴴ) =
        (M₀s t pa p q τ).map κ)
    (hPR : ∀ t, ∀ pa : Σ a, E a, pa.1 ∈ S → ∀ (p : Path J₀ (inp pa.1)) (q : Path J₀ (out pa.1)), EndsAgree p q →
      ∀ τ, wordFrame (Q.W₀ crd) (out pa.1) q * (wordFrame (Q.W₀ crd) (out pa.1) q)ᴴ * (M₀s t pa p q τ).map κ =
        (M₀s t pa p q τ).map κ) :
    AtomFramesL Φ Cf σ' P κ e (sd := sd * 2) s σ S kt (fun t => Q.qPadBlkFSum spS (M₀s t) (Bs t)) (Q.Wfull crd) where
  legs := legs
  idx := idx
  idx_lt := idx_lt
  Ψ := Ψ
  G := Gm
  G_real := G_real
  dec := dec
  rel t a ha p q h := by
    rw [qPadBlkFSum, padBlk_map, ← fibreBlkK_full]
    refine Q.rel_padded_liveSum crd spS (kronFam Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a)))) (hlive t)
      (ΨE t) (Sq t) (hsumE t) _ a p q (fun ε τ => (M₀s t ⟨a, ε⟩ p q τ).map κ) ?_ (fun ε => hM₀ t ⟨a, ε⟩ ha p q h)
      (fun ε => hP t ⟨a, ε⟩ ha p q h)
    have hmap := fun (X : E a → Matrix (WordIdx dQ (out a)) (WordIdx dQ (inp a)) P.K) => map_sum_univ κ X
    rw [hmap]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [map_sum_fin2]
    simp only [krW_map, hB t ⟨a, ε⟩ ha p q h]
  relR t a ha q p h := by
    have hpq : EndsAgree p q := ⟨h.1.symm, h.2.symm⟩
    have hmap : ((Q.qPadBlkFSum spS (M₀s t) (Bs t) a p q)ᵀ.map σ).map κ =
        ((Q.qPadBlkFSum spS (M₀s t) (Bs t) a p q).map κ)ᴴ := by
      ext i j
      simp [hκσ]
    rw [hmap, qPadBlkFSum, padBlk_map, padBlk_conjTranspose, ← fibreBlkK_full]
    refine Q.rel_padded_liveSum crd spS (inp := out) (out := inp)
      (kronFam Φ (someL σ') (inp := out) (out := inp) (fun a b c => (Ψ a (tagPointAt ι e t (idx a)) b c)ᴴ))
      (kronFam_adjoint_vanish live (hlive t)) (fun pa b c => (ΨE t pa b c)ᴴ) (Sq t).adjoint
      (fun a' b c => by rw [liveFam_kronFam_adjoint, ← hsumE t a' b c, conjTranspose_sum]) _ a q p
      (fun ε τ => ((M₀s t ⟨a, ε⟩ p q τ).map κ)ᴴ) ?_ (fun ε τ => ?_) (fun ε τ => ?_)
    · have hmap := fun (X : E a → Matrix (WordIdx dQ (out a)) (WordIdx dQ (inp a)) P.K) => map_sum_univ κ X
      have hct := fun (X : E a → Matrix (WordIdx dQ (out a)) (WordIdx dQ (inp a)) ℂ) =>
        conjTranspose_sum Finset.univ X
      rw [hmap, hct]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [map_sum_fin2, conjTranspose_sum]
      simp only [krW_map, hB t ⟨a, ε⟩ ha p q hpq, krW_conjTranspose, QSplitK.adjoint, h.1, h.2]
    · rw [(Sq t).adjoint_blk₀ ⟨a, ε⟩ p q hpq τ]
      exact hM₀R t ⟨a, ε⟩ ha p q hpq τ
    · have e1 := congrArg Matrix.conjTranspose (hPR t ⟨a, ε⟩ ha p q hpq τ)
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] at e1
      simpa only [Matrix.mul_assoc] using e1

end QTuplesF

end Frames

section Cups

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin T.letters → ι} (LB : LetterBends ρ F σ')
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]

open scoped Ribbon.Notation.K₀_2

namespace QTuplesF

variable {C : QCoordsK (liveCoords K₀ live)} {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (Q : QTuplesF C G k s) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  (σ : P.K →+* P.K) (hσ : ∀ z, κ (σ z) = star (κ z))

end QTuplesF

end Cups

end SymPlGH.Evaluation.Ordinary.TypedRecord
