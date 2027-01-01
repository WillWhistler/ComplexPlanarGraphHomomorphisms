module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelFlipValues
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPrefixAbsorb
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelSupport
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreReadings
public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFramesOf
public import SymPlGH.Problem.ScaledRecordFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The summed norms and the trace kernels of the prefixes as fibre readings

See Lemmas 17.27, 17.26, 17.24 and 12.8.

* The labelled evaluation of a closed expression over atoms with labelled frames, read at tuples of tags, is the
  labelled evaluation of the fibre blocks of their maps at the points of the tags (`map_lvalB_closed_relL`). When these
  fibre blocks evaluate on the expression as blocks whose closed value is the same at every exterior label, so is the
  value, and **the sum over the exterior labels is a scaled fibre reading at one label** (`sum_mem_scaled_of_relL`).
* The reflected copies of atoms with labelled frames have the conjugate transposed fibre blocks
  (`lvalB_reflect_fibre`). Two families of blocks evaluate alike on the test of an expression, the expression followed
  by its reflected copy, when they do on the expression (`lvalB_testE_congr`).
* The list kernels of an expression with labelled references, over kernels of the forgotten atoms, are those of the
  expression with references (`lkval_decorateL_forget`), and states with the same list kernels have the same
  coefficients (`stateCoefAll_congr`).
* The layers of the first groups build when the layers of all the groups run (`build_take_of_run`), and every reader
  of a prefix of whole groups carries the references of its own tag (`prefix_readerRefs`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open SymPlGH.Problem.CaiChen
open Matrix
open scoped Matrix BigOperators

/-! ## Closed values over atoms with labelled frames -/

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι} {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ}
  {e : Fin d ≃ Fin Dp} {sd : ℕ} [NeZero sd] {s : Fin n → ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The labelled evaluation of a closed expression over atoms with labelled frames is that of the fibre blocks of
their maps at the points of the tags** (Section 17). -/
theorem map_lvalB_closed_relL {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (R : AtomRelL Φ C σ' P κ e s S k M W) (E : PExpr A inp out [] []) (hS : ∀ a ∈ PExpr.atoms E, a ∈ S)
    (t : Fin k → Fin d) (x : J₀) :
    κ (lvalB (M t) E (atLabel x, ()) (atLabel x, ())) =
      lvalB (fibreBlkΨ Φ (someL σ') (fun a => R.Ψ a (tagPointAt ι e t (R.idx a)))) E (atLabel x, ())
        (atLabel x, ()) := by
  classical
  let blkS : ∀ a : A, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) ℂ :=
    fun a p q => if a ∈ PExpr.atoms E then (M t a p q).map κ else 0
  let blkProgram : ∀ a : A, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (pdim Φ (someL σ')) (out a)) (WordIdx (pdim Φ (someL σ')) (inp a)) ℂ :=
    fun a p q => if a ∈ PExpr.atoms E then
      fibreBlkΨ Φ (someL σ') (fun a => R.Ψ a (tagPointAt ι e t (R.idx a))) a p q else 0
  have hW : ∀ a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      blkS a p q * wordFrame W (inp a) p = wordFrame W (out a) q * blkProgram a p q := by
    intro a p q h0 h1
    by_cases ha : a ∈ PExpr.atoms E
    · simp only [blkS, blkProgram, ha, ↓reduceIte]
      exact R.rel t a (hS a ha) p q ⟨h0, h1⟩
    · simp [blkS, blkProgram, ha]
  have hS' : lvalB (fun a p q => (M t a p q).map κ) E = lvalB blkS E :=
    lvalB_congr_ends E fun a ha p q _ _ => by simp only [blkS, ha, ↓reduceIte]
  have hP' : lvalB blkProgram E = lvalB (fibreBlkΨ Φ (someL σ') (fun a => R.Ψ a (tagPointAt ι e t (R.idx a)))) E :=
    lvalB_congr_ends E fun a ha p q _ _ => by simp only [blkProgram, ha, ↓reduceIte]
  have hκ : κ (lvalB (M t) E (atLabel x, ()) (atLabel x, ())) = lvalB blkS E (atLabel x, ()) (atLabel x, ()) := by
    rw [← hS', lvalB_map κ (M t) E, Matrix.map_apply]
  rw [hκ, lvalB_frame_closed W hW E x, hP']

end Fibre

/-! ## Tests of an expression -/

section Tests

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {dim : Fin n → ℕ} {K : Type} [CommRing K] (σ : K →+* K)

end Tests

/-! ## Forgetting the label references in the list kernels -/

section ForgetKernels

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {S : CouponSignature n} {nC : ℕ} (f fr : ℕ → TagRefsL nC)
  (G : RefAtom (withReaders S) → List Λ → List Λ → List (Fin d) → List (Fin d) → K)

/-- **The labelled list kernel of an expression with labelled references, over kernels of the forgotten atoms,** is
the labelled list kernel of the expression with the forgotten references, when every reader carries the references of
its own tag. -/
theorem lkval_decorateL_forget :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (i t : ℕ),
      (∀ j < tagCount e, (fr (t + j)).1 = Ribbon.readerRefs (t + j)) →
      PExpr.lkval s (fun a => G (forgetL a)) (decorateL f fr e i t) =
        PExpr.lkval s G (decorate (fun j => (f j).1) e i t)
  | _, _, .coupon k, i, t, _ => by
    simp only [decorateL, decorate]
    rw [lkval_castP, lkval_castP]
    rfl
  | _, _, .id _, _, _, _ => rfl
  | _, _, .read a, i, t, h => by
    have h0 := h 0 (by simp [tagCount])
    simp only [add_zero] at h0
    simp only [decorateL, decorate]
    rw [lkval_castP, lkval_castP]
    funext ql ys pl xs
    simp only [PExpr.lkval, forgetL, h0]
  | _, _, .comp e₁ e₂, i, t, h => by
    have h₁ := lkval_decorateL_forget e₁ i t (fun j hj => h j (by simp only [tagCount]; omega))
    have h₂ := lkval_decorateL_forget e₂ (i + couponCount e₁) (t + tagCount e₁) (fun j hj => by
      rw [show t + tagCount e₁ + j = t + (tagCount e₁ + j) by omega]
      exact h _ (by simp only [tagCount]; omega))
    simp only [decorateL, decorate]
    funext ql ys pl xs
    simp only [PExpr.lkval, h₁, h₂]
  | _, _, .tensor e₁ e₂, i, t, h => by
    have h₁ := lkval_decorateL_forget e₁ i t (fun j hj => h j (by simp only [tagCount]; omega))
    have h₂ := lkval_decorateL_forget e₂ (i + couponCount e₁) (t + tagCount e₁) (fun j hj => by
      rw [show t + tagCount e₁ + j = t + (tagCount e₁ + j) by omega]
      exact h _ (by simp only [tagCount]; omega))
    simp only [decorateL, decorate]
    funext ql ys pl xs
    simp only [PExpr.lkval, h₁, h₂]

end ForgetKernels

section States

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ)

/-- The coefficients of two states with the same labelled list kernels agree. -/
theorem stateCoefAll_congr {A B : Type} {inp out : A → List (Fin n)} {inp' out' : B → List (Fin n)}
    {g : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K}
    {g' : B → List Λ → List Λ → List (Fin d) → List (Fin d) → K} {M : List (Fin n)}
    (Q : PExpr A inp out [] M) (Q' : PExpr B inp' out' [] M) (h : PExpr.lkval s g Q = PExpr.lkval s g' Q')
    (lw uw rw : List (Fin n)) : stateCoefAll s g Q lw uw rw = stateCoefAll s g' Q' lw uw rw := by
  funext i
  simp only [stateCoefAll, stateCoefAt, h]

end States

namespace Ribbon

/-! ## The prefixes of the compiled expression -/

section Prefixes

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **The layers of the first groups build** when the layers of all the groups run from `[A]` to the empty word. -/
theorem build_take_of_run (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ) :
    ∃ (w : List (CompiledLetter N)) (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
      buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩ := by
  have hflat : groups.flatMap (Group.layers ρ.words) =
      (groups.take j).flatMap (Group.layers ρ.words) ++ (groups.drop j).flatMap (Group.layers ρ.words) := by
    conv_lhs => rw [← List.take_append_drop j groups]
    rw [List.flatMap_append]
  rw [hflat, runLayers_append] at hrun
  obtain ⟨w, hw, -⟩ := Option.bind_eq_some_iff.1 hrun
  obtain ⟨e, he⟩ := buildLayers_of_run ρ [.even] w _ hw
  exact ⟨w, e, he⟩

/-- Every reader of a prefix of whole groups carries the references of its own tag. -/
theorem prefix_readerRefs (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) :
    ∀ i < tagCount (prefixExpr ρ e), (compiledReaderRefsL ρ cfg groups (0 + i)).1 = readerRefs (0 + i) := by
  intro i hi
  have hte : tagCount e = readCount ((groups.take j).flatMap (Group.layers ρ.words)) := by
    have := tagCount_foldl ρ [.even] _ [.even] (Expr.id _) w e hb
    simpa only [tagCount, zero_add] using this
  have htR : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  have htP : tagCount (prefixExpr ρ e) = tagCount e := by
    simp only [prefixExpr, tagCount, htR]
    rw [tagCount_castExpr, zero_add]
  have hflat : groups.flatMap (Group.layers ρ.words) =
      (groups.take j).flatMap (Group.layers ρ.words) ++ (groups.drop j).flatMap (Group.layers ρ.words) := by
    conv_lhs => rw [← List.take_append_drop j groups]
    rw [List.flatMap_append]
  refine compiledReaderRefsL_fst ρ cfg groups (0 + i) ?_
  rw [hflat, readCount_append]
  rw [htP, hte] at hi
  omega

end Prefixes

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
