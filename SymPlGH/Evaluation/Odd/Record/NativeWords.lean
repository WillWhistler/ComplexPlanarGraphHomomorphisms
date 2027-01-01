module

public import SymPlGH.Evaluation.Odd.Detectors.ProjLetters
public import SymPlGH.Evaluation.Odd.Fine.OpenedFrameActual
public import SymPlGH.Decision.GroupBound.SubfieldMatrices

@[expose] public section

attribute [local simp] Function.swap

/-!
# The actual maps of the words in native coordinates (Sections 15, 41 and 44)

Section 15 (the actual maps of the opened words are compressions of members of the palette, and the supported
actual maps restrictions of actual maps to the ranges of actual projections), Section 41 (the tables of the palette
over `ℚ(ζ_h)`) and Section 44 (the native ambient legs are kept and extended by zero with their supported projections;
the single joins and the insertion have representatives over `ℚ(ζ_h)`).

A **native reading** of the words (`NativeReading`) is an isometry of the realization of every word into coordinates
of its own; an actual class is **native** (`NativeReading.Native`) when every actual map, read through these isometries,
is a multiple of a matrix over a subfield `T`:

* `NativeReading.ext`, `NativeReading.native_ext`: **the native reading of the words in range letters**, through the
  isometries into their base words: the supported actual maps are native when the actual maps of the base words are,
  the range projections of the isometries being actual;
* `Fine.PaletteFrameData.natReading`, `Fine.PaletteFrameData.native_frameAct`: **the native reading of the opened words
  of a palette frame data**, through the opening, the regular coordinates and the chart of the frame beside the word:
  the actual maps of the frame bank are native when the opening is full (`V Vᴴ = 1`), the regular projection and the
  range projections of the word charts read over `T`, and the members read as multiples of matrices over `T`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Decision.GroupBound
open scoped Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A native reading of the words**: an isometry of the realization of every word into coordinates of its own. -/
structure NativeReading {L₀ : Type} (read₀ : L₀ → BimCat F) where
  /-- The native coordinates of a word. -/
  pins : Word L₀ → Type
  [fin : ∀ u, Fintype (pins u)]
  /-- The isometry of the realization of a word into its native coordinates. -/
  N : ∀ u, Matrix (pins u) (Words.real read₀ u).bim.ι ℂ
  iso : ∀ u, (N u)ᴴ * N u = 1

attribute [instance] NativeReading.fin

namespace NativeReading

variable {L₀ : Type} {read₀ : L₀ → BimCat F}

/-- **An actual class is native for a reading**: every actual map, read through the isometries of its two words, is a
multiple of a matrix over `T`. -/
def Native (Nr : NativeReading read₀) (T : IntermediateField ℚ ℂ)
    (act : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F)))) : Prop :=
  ∀ {u v : Word L₀} (f : @Quiver.Hom (Words read₀) _ u v), f ∈ act.actual →
    ScaledIn T (Nr.N v * BimCat.mat f.hom * (Nr.N u)ᴴ)

variable {Lx : Type} {B : Lx → BimCat F} {β : Lx → Word L₀} {j : ∀ a, B a ⟶ Words.real read₀ (β a)}

/-- **The native reading of the words in range letters**: the isometry of a word into its base word, then the native
reading of the base word. -/
def ext (Nr : NativeReading read₀) (hj : ∀ a, j a ≫ BimCat.adj (j a) = 𝟙 _) : NativeReading B where
  pins y := Nr.pins (baseWord β y)
  N y := Nr.N (baseWord β y) * BimCat.mat (liftJ B β j y)
  iso y := by
    have h := liftJ_iso (d := BimCat.bimMonoidalDagger (F := F)) (B := B) (β := β) (j := j) hj y
    have hm := congrArg BimCat.mat h
    rw [BimCat.mat_comp, BimCat.mat_id] at hm
    change (BimCat.mat (BimCat.adj (liftJ B β j y))) * BimCat.mat (liftJ B β j y) = 1 at hm
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Nr.N (baseWord β y))ᴴ, Nr.iso,
      Matrix.one_mul]
    rw [BimCat.mat_adj] at hm
    exact hm

/-- **The supported actual maps of the words in range letters are native** when the actual maps of the base words are:
`f = J_u g J_v^*` reads as `(N J_v J_v^* N^*)(N g N^*)(N J_u J_u^* N^*)`, the range projections being actual. -/
theorem native_ext (Nr : NativeReading read₀) {T : IntermediateField ℚ ℂ}
    {act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F)))} (hN : Nr.Native T act₀)
    (hj : ∀ a, j a ≫ BimCat.adj (j a) = 𝟙 _)
    (hp : ∀ a, (InducedCategory.homMk (BimCat.adj (j a) ≫ j a) : @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈
      act₀.actual) :
    (Nr.ext hj).Native T (rangeLetterAct act₀ B β j hj hp) := by
  intro u v f hf
  obtain ⟨g, hg, ef⟩ := hf
  have hpu := liftJ_proj (d := BimCat.bimMonoidalDagger (F := F)) (B := B) (β := β) (j := j) act₀ hp u
  have hpv := liftJ_proj (d := BimCat.bimMonoidalDagger (F := F)) (B := B) (β := β) (j := j) act₀ hp v
  have e : (Nr.ext hj).N v * BimCat.mat f.hom * ((Nr.ext hj).N u)ᴴ =
      (Nr.N (baseWord β v) * BimCat.mat (BimCat.adj (liftJ B β j v) ≫ liftJ B β j v) *
          (Nr.N (baseWord β v))ᴴ) *
        (Nr.N (baseWord β v) * BimCat.mat g.hom * (Nr.N (baseWord β u))ᴴ) *
        (Nr.N (baseWord β u) * BimCat.mat (BimCat.adj (liftJ B β j u) ≫ liftJ B β j u) *
          (Nr.N (baseWord β u))ᴴ) := by
    change Nr.N (baseWord β v) * BimCat.mat (liftJ B β j v) * BimCat.mat f.hom *
      (Nr.N (baseWord β u) * BimCat.mat (liftJ B β j u))ᴴ = _
    rw [show f.hom = liftJ B β j u ≫ g.hom ≫ BimCat.adj (liftJ B β j v) from ef]
    simp only [BimCat.mat_comp, BimCat.mat_adj, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Nr.N (baseWord β v))ᴴ (Nr.N (baseWord β v)), Nr.iso, Matrix.one_mul,
      ← Matrix.mul_assoc (Nr.N (baseWord β u))ᴴ (Nr.N (baseWord β u)), Nr.iso, Matrix.one_mul]
  rw [e]
  exact ((hN _ hpv).mul (hN g hg)).mul (hN _ hpu)

end NativeReading

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd.Fine.PaletteFrameData

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Decision.GroupBound
  SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.Record.Direct
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))
  {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} (Dp : PaletteFrameData Pal F Y)

/-- The reading of a word as the opening of its carrier, in the coordinates of the opening. -/
def openMat (u : Word L) : Matrix (Fin r × wordTy Y u) (Words.real (letterRead R hV hp P pass) u).bim.ι ℂ :=
  Matrix.of fun i j => BimCat.mat (wordIso R hV hp P pass u).hom i j

/-- The opened map of a word in native coordinates is an isometry. -/
theorem openMat_iso (u : Word L) : (openMat R hV hp P pass u)ᴴ * openMat R hV hp P pass u = 1 := by
  change (BimCat.mat (wordIso R hV hp P pass u).hom)ᴴ * BimCat.mat (wordIso R hV hp P pass u).hom = 1
  rw [← BimCat.mat_adj, adj_wordIso, ← BimCat.mat_comp, Iso.hom_inv_id, BimCat.mat_id]

/-- **The native reading of the opened words of a palette frame data**: the reading of a word as the opening of its
carrier, the coordinates `V ⊗ 1` of the opening, the regular coordinates `ι ⊗ 1` of the frame, then the chart of the
frame beside the word. -/
def natReading : ReadWords.NativeReading (letterRead R hV hp P pass) where
  pins u := Fin (len (frameCableWord fun i => Dp.codeWord (sort i)) + Dp.palLen u) → Fin q ⊕ Fin q
  N u := Dp.fullChart sort u * (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) *
    (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) * openMat R hV hp P pass u
  iso u := by
    have hR : (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ * (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) =
        1 := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, R.iso, Matrix.one_mul, one_kronecker_one]
    have hW : (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) =
        1 := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hV.iso, Matrix.one_mul, one_kronecker_one]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Dp.fullChart sort u)ᴴ, Dp.full_iso sort u, Matrix.one_mul,
      ← Matrix.mul_assoc (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ, hR, Matrix.one_mul,
      ← Matrix.mul_assoc (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ, hW, Matrix.one_mul, openMat_iso]

variable {T : IntermediateField ℚ ℂ}

/-- **The actual maps of the opened words of a palette frame data are native** when the opening is full, the regular
projection and the range projections of the word charts read over `T` and the members read as multiples of matrices over
`T`: an actual map is the compression `(ιᴴ ⊗ 1) M (ι ⊗ 1)` of a member `M` commuting with the regular projection `Q`,
and reads as `(C_v Q C_vᴴ)(C_v M C_uᴴ)`. -/
theorem native_frameAct (B : FrameBank (sort := sort) (Y := Y) P) (h_vv : V * Vᴴ = 1)
    (hreg : InField T (Dp.frameChart sort * (R.ι * R.ιᴴ) * (Dp.frameChart sort)ᴴ))
    (hpal : ∀ u, InField T (Dp.palChart u * (Dp.palChart u)ᴴ))
    (hB : ∀ {u v : Word L} {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}, M ∈ B.mem u v →
      ScaledIn T (Dp.fullChart sort v * M * (Dp.fullChart sort u)ᴴ)) :
    (natReading R hV hp P pass Dp).Native T (frameAct R hV hp P pass B) := by
  intro u v f hf
  obtain ⟨g, ⟨hgb, M, hM, rM, rfl⟩, ef⟩ := hf
  have hWW : ∀ w : Word L, (V ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ)) *
      (V ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ))ᴴ = 1 := fun w => by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h_vv, Matrix.one_mul, one_kronecker_one]
  have hmid : openMat R hV hp P pass v * BimCat.mat f.hom * (openMat R hV hp P pass u)ᴴ =
      (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * FrameBank.cmp (R := R) M *
        (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) := by
    have h := congrArg BimCat.mat ef
    change BimCat.mat ((wordIso R hV hp P pass u).inv ≫ f.hom ≫ (wordIso R hV hp P pass v).hom) =
      (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * FrameBank.cmp (R := R) M *
        (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) at h
    rw [BimCat.mat_comp, BimCat.mat_comp, ← adj_wordIso, BimCat.mat_adj] at h
    rw [← h]
    rfl
  have hQ : (R.ι ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * FrameBank.cmp (R := R) M *
      (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * M := by
    unfold FrameBank.cmp
    rw [conjTranspose_kronecker, conjTranspose_one]
    have e1 : ∀ w : Word L, (R.ι ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ)) *
        (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ)) = (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ) :=
      fun w => by rw [← mul_kronecker_mul, Matrix.one_mul]
    have e3 : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
        ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ) := by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.ιᴴ, R.iso, Matrix.one_mul]
    calc (R.ι ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
          (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ) * M * (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) *
          (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))
        = ((R.ι ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
            (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))) * M *
          ((R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) *
            (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) := by simp only [Matrix.mul_assoc]
      _ = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * M := by
        rw [e1 v, e1 u, Matrix.mul_assoc, rM, ← Matrix.mul_assoc, e3]
  have hC : Dp.fullChart sort v * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
      (Dp.fullChart sort v)ᴴ =
      ((Dp.frameChart sort * (R.ι * R.ιᴴ) * (Dp.frameChart sort)ᴴ) ⊗ₖ (Dp.palChart v * (Dp.palChart v)ᴴ)).submatrix
        (Fin.appendEquiv _ _).symm (Fin.appendEquiv _ _).symm := by
    change (Dp.frameChart sort ⊗ₖ Dp.palChart v).submatrix (Fin.appendEquiv _ _).symm (Equiv.refl _) *
        ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)).submatrix (Equiv.refl _) (Equiv.refl _) *
        ((Dp.frameChart sort ⊗ₖ Dp.palChart v).submatrix (Fin.appendEquiv _ _).symm (Equiv.refl _))ᴴ = _
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
  have e : (natReading R hV hp P pass Dp).N v * BimCat.mat f.hom * ((natReading R hV hp P pass Dp).N u)ᴴ =
      (Dp.fullChart sort v * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * (Dp.fullChart sort v)ᴴ) *
        (Dp.fullChart sort v * M * (Dp.fullChart sort u)ᴴ) := by
    change Dp.fullChart sort v * (R.ι ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
        (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * openMat R hV hp P pass v * BimCat.mat f.hom *
        (Dp.fullChart sort u * (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) *
          (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) * openMat R hV hp P pass u)ᴴ = _
    calc _ = Dp.fullChart sort v * ((R.ι ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
            ((V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * (openMat R hV hp P pass v * BimCat.mat f.hom *
              (openMat R hV hp P pass u)ᴴ) * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ) *
            (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ) * (Dp.fullChart sort u)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Dp.fullChart sort v * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * M) *
            (Dp.fullChart sort u)ᴴ := by
          have hsand : (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
              ((V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * FrameBank.cmp (R := R) M *
                (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ =
              FrameBank.cmp (R := R) M := by
            rw [show (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
                ((V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * FrameBank.cmp (R := R) M *
                  (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ =
                ((V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ) *
                  FrameBank.cmp (R := R) M *
                  ((V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ)
                by simp only [Matrix.mul_assoc], hWW v, hWW u, Matrix.one_mul, Matrix.mul_one]
          rw [hmid, hsand, hQ]
      _ = _ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Dp.fullChart sort v)ᴴ (Dp.fullChart sort v), Dp.full_iso sort v, Matrix.one_mul]
  rw [e, hC]
  exact (((hreg.kronecker (hpal v)).submatrix _ _).scaled_in).mul (hB hM)

end SymPlGH.Evaluation.Odd.Fine.PaletteFrameData
